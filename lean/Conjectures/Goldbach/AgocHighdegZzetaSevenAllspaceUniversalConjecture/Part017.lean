import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part016
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part015
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part007
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part011
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharShifts
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part013

-- RaySelberg
section
/-!
# Exact finite Selberg weights

The large-prime cutoff is by the norm of a squarefree ideal. The
normalizing factor admits a lower bound with the entire small-prime
product and the residue of the Dedekind zeta function, without a
smoothness loss or an estimate for a growing modulus.
-/

open NumberField CMGold Filter
open scoped Classical BigOperators
noncomputable section
namespace Seven

def ballReciprocal (D : ℕ) := ∑ I ∈ idealBall K D, 1 / (Ideal.absNorm I : ℝ)

private lemma ballReciprocal_step (D : ℕ) :
    ballReciprocal (D+1) - ((idealBall K (D+1)).card : ℝ) / (D+1) =
    ballReciprocal D - ((idealBall K D).card:ℝ) / (D+1) := by
  have hs : idealBall K D ⊆ idealBall K (D+1) :=
    fun _ h => mem_idealBall.mpr ⟨(mem_idealBall.mp h).1,(mem_idealBall.mp h).2.trans
      (Nat.le_succ D)⟩
  have he (I : Ideal O) (h : I ∈ idealBall K (D+1) \ idealBall K D) :
      1/(Ideal.absNorm I:ℝ) = 1 / ((D:ℝ)+1) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hne,hle⟩ := mem_idealBall.mp h₁
    have hlt : D < Ideal.absNorm I := lt_of_not_ge fun h => h₂ (mem_idealBall.mpr ⟨hne,h⟩)
    rw [show Ideal.absNorm I = D+1 by omega, Nat.cast_add,Nat.cast_one]
  have hc : ((idealBall K (D+1) \ idealBall K D).card:ℝ) + (idealBall K D).card =
      (idealBall K (D+1)).card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hs
  rw [ballReciprocal, ← Finset.sum_sdiff hs, Finset.sum_congr rfl he, Finset.sum_const,
    nsmul_eq_mul, ← hc, ballReciprocal]
  ring

theorem ballReciprocal_lower {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, c * Real.log D ≤ ballReciprocal D := by
  let a := (c+dedekindZeta_residue K)/2
  have ha : c < a := by unfold a; linarith
  have ha' : a < dedekindZeta_residue K := by unfold a; linarith
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp ((tendsto_card_idealBall_div K).eventually
    (lt_mem_nhds ha') |>.and (eventually_gt_atTop 0))
  let C := a*harmonic D₀ + ((idealBall K D₀).card:ℝ)/D₀ - ballReciprocal D₀
  have hstep (D : ℕ) (h : D₀ ≤ D) :
      a*harmonic D - C ≤ ballReciprocal D - ((idealBall K D).card:ℝ)/D := by
    induction D, h using Nat.le_induction with
    | base => unfold C; linarith
    | succ D h ih =>
      obtain ⟨hd,hp⟩ := hD₀ D h
      change a < ((idealBall K D).card:ℝ)/D at hd
      have hp' : (0:ℝ) < D := Nat.cast_pos.mpr hp
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
        Nat.cast_one, ballReciprocal_step]
      have hh : a * ((D:ℝ)+1)⁻¹ ≤ ((idealBall K D).card:ℝ)/D -
          ((idealBall K D).card:ℝ)/(D+1) := by
        refine (mul_le_mul_of_nonneg_right hd.le (by positivity :
          (0:ℝ) ≤ ((D:ℝ)+1)⁻¹)).trans_eq ?_
        field_simp
        ring
      linarith
  filter_upwards [eventually_ge_atTop D₀, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (C/(a-c)))]
    with D hD hh
  have hb : C ≤ Real.log D * (a-c) := (div_le_iff₀ (sub_pos.mpr ha)).mp hh
  have hw := log_le_harmonic_floor (D:ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast] at hw
  linarith [hstep D hD,mul_le_mul_of_nonneg_left hw (hc.trans ha).le,
    show 0 ≤ ((idealBall K D).card:ℝ)/D by positivity]

def primeDensity (A : Finset (Ideal O)) : ℝ :=
  ∏ P ∈ A, (1-1/(Ideal.absNorm P:ℝ))

lemma primeDensity_pos {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    0 < primeDensity A := by
  apply Finset.prod_pos
  intro P h
  have h₂ : (1:ℝ) < Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hp P h)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < Ideal.absNorm P)).mpr (by linarith))

def smoothBall (A : Finset (Ideal O)) (D : ℕ) :=
  (idealBall K D).filter fun I => ∀ P : Ideal O, Prime P → P ∣ I → P ∈ A

private lemma smoothBall_divisor {A : Finset (Ideal O)} {D : ℕ} {I J : Ideal O}
    (h : I ∈ smoothBall A D) (hd : J ∣ I) : J ∈ smoothBall A D := by
  obtain ⟨hI,hf⟩ := Finset.mem_filter.mp h
  obtain ⟨hne,hn⟩ := mem_idealBall.mp hI
  exact Finset.mem_filter.mpr ⟨mem_idealBall.mpr
    ⟨ne_zero_of_dvd_ne_zero hne hd,(absNorm_le_of_dvd hne hd).trans hn⟩,
    fun P hp hP => hf P hp (hP.trans hd)⟩

private lemma sum_mult_smoothBall {A : Finset (Ideal O)} {D : ℕ} {M : Ideal O} (hm : M ≠ 0)
    {B : Finset (Ideal O)} (hs : B ⊆ smoothBall A D) (hd : ∀ I ∈ B, M ∣ I) :
    (∑ I ∈ B, 1/(Ideal.absNorm I:ℝ)) ≤
      1/(Ideal.absNorm M:ℝ) * ∑ I ∈ smoothBall A D, 1/(Ideal.absNorm I:ℝ) := by
  have hsub : B ⊆ (smoothBall A D).image (M * ·) := by
    intro I hI
    obtain ⟨J,hJ⟩ := hd I hI
    exact Finset.mem_image.mpr ⟨J,smoothBall_divisor (hs hI)
      (by rw [hJ]; exact dvd_mul_left _ _),hJ.symm⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hm h),Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [map_mul,Nat.cast_mul,one_div_mul_one_div]

lemma smoothBall_density (A : Finset (Ideal O)) (hp : ∀ P ∈ A, Prime P) (D : ℕ) :
    primeDensity A * (∑ I ∈ smoothBall A D, 1/(Ideal.absNorm I:ℝ)) ≤ 1 := by
  induction A using Finset.induction_on with
  | empty =>
    have hs : smoothBall ∅ D ⊆ {(1:Ideal O)} := by
      intro I hI
      rw [Finset.mem_singleton, Ideal.one_eq_top, ← Ideal.isUnit_iff]
      by_contra hn
      obtain ⟨P,hP,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hn
        (mem_idealBall.mp (Finset.mem_filter.mp hI).1).1
      exact Finset.notMem_empty _ ((Finset.mem_filter.mp hI).2 P
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP) hdiv)
    rw [primeDensity,Finset.prod_empty,one_mul]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq
      (by simp)
  | @insert P A hP ih =>
    have hA (J) (h : J ∈ A) := hp J (Finset.mem_insert_of_mem h)
    have h := hp P (Finset.mem_insert_self _ _)
    let S := smoothBall (insert P A) D
    have hs : S.filter (fun I => ¬P ∣ I) ⊆ smoothBall A D := by
      intro I hI
      obtain ⟨hI,hnd⟩ := Finset.mem_filter.mp hI
      obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hI
      refine Finset.mem_filter.mpr ⟨hi,?_⟩
      intro Q hQ hd
      rcases Finset.mem_insert.mp (hf Q hQ hd) with he|he
      · exact (hnd (he ▸ hd)).elim
      · exact he
    have hsum := sum_mult_smoothBall h.ne_zero (B := S.filter (P ∣ ·))
      (Finset.filter_subset _ _) (fun _ hI => (Finset.mem_filter.mp hI).2)
    have hsum' := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun I _ _ => by positivity : ∀ I ∈ smoothBall A D, I ∉ S.filter (fun I => ¬P ∣ I) →
        0 ≤ 1/(Ideal.absNorm I:ℝ))
    have hb := Finset.sum_filter_add_sum_filter_not S (P ∣ ·) (fun I => 1/(Ideal.absNorm I:ℝ))
    rw [primeDensity,Finset.prod_insert hP,mul_comm _ (∏ Q ∈ A, _),mul_assoc]
    apply le_trans _ (ih hA)
    apply mul_le_mul_of_nonneg_left _ (primeDensity_pos hA).le
    unfold S at hb hsum hsum'
    linarith

def selCost (P : Ideal O) : ℝ := 1 / ((Ideal.absNorm P:ℝ) - 1)

def selPack (A : Finset (Ideal O)) (D : ℕ) :=
  A.powerset.filter fun s => (∏ P ∈ s, Ideal.absNorm P) ≤ D

def selG (A : Finset (Ideal O)) (D : ℕ) : ℝ :=
  ∑ s ∈ selPack A D, ∏ P ∈ s, selCost P

lemma selCost_pos {P : Ideal O} (hp : Prime P) : 0 < selCost P :=
  one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast two_le_absNorm_of_prime hp))

lemma selG_ge_one {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) {D : ℕ} (hD : 1 ≤ D) :
    1 ≤ selG A D := by
  have hs : ∅ ∈ selPack A D := by simp [selPack,hD]
  have hn (s) (h : s ∈ selPack A D) : 0 ≤ ∏ P ∈ s, selCost P := Finset.prod_nonneg
    fun P hP => (selCost_pos (hp P ((Finset.mem_powerset.mp (Finset.mem_filter.mp h).1) hP))).le
  exact le_trans (le_of_eq (Finset.prod_empty (f := selCost)).symm) (Finset.single_le_sum hn hs)

private lemma prime_product_dvd {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) {I : Ideal O}
    (hd : ∀ P ∈ A, P ∣ I) : ∏ P ∈ A,P ∣ I := by
  have hc : (A : Set (Ideal O)).Pairwise IsCoprime := by
    intro P hP Q hQ h
    let _ := (Ideal.isPrime_of_prime (hp P hP)).isMaximal (hp P hP).ne_zero
    let _ := (Ideal.isPrime_of_prime (hp Q hQ)).isMaximal (hp Q hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal h
  rw [Ideal.dvd_iff_le,Ideal.prod_eq_iInf_of_pairwise_isCoprime hc]
  exact le_iInf fun P => le_iInf fun h => Ideal.dvd_iff_le.mp (hd P h)

private lemma selCost_density {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    (∏ P ∈ A, selCost P) * primeDensity A = 1 / (Ideal.absNorm (∏ P ∈ A,P) : ℝ) := by
  rw [primeDensity, ← Finset.prod_mul_distrib,map_prod,Nat.cast_prod,one_div,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun P hP => ?_
  have hn : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
  have h1 : (0:ℝ) < Ideal.absNorm P-1 := by linarith
  have h0 : (0:ℝ) < Ideal.absNorm P := by linarith
  unfold selCost
  field_simp

/-- S contains every prime omitted at the lower end, including every
    prime in the growing modulus. A is the actual set of large primes.
    Neither the cutoff nor the excluded set needs to be fixed. -/
theorem selG_lower {A S : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hs : ∀ P ∈ S, Prime P) (hdis : Disjoint S A) (D : ℕ)
    (hcover : ∀ P : Ideal O, Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) :
    primeDensity S * ballReciprocal D ≤ selG A D := by
  let supp := fun I : Ideal O => A.filter (· ∣ I)
  have hmap (I) (hI : I ∈ idealBall K D) : supp I ∈ selPack A D := by
    have hd : (∏ P ∈ supp I,P) ∣ I :=
      prime_product_dvd (fun P h => hp P (Finset.mem_filter.mp h).1)
        (fun _ h => (Finset.mem_filter.mp h).2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    have hh := (absNorm_le_of_dvd (mem_idealBall.mp hI).1 hd).trans (mem_idealBall.mp hI).2
    rwa [map_prod] at hh
  rw [ballReciprocal,← Finset.sum_fiberwise_of_maps_to hmap,Finset.mul_sum,selG]
  refine Finset.sum_le_sum fun s h => ?_
  have hsub : s ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hsp (P) (h : P ∈ s) := hp P (hsub h)
  have hunion (P) (h : P ∈ S ∪ s) : Prime P :=
    (Finset.mem_union.mp h).elim (hs P) (hsp P)
  have hM : (∏ P ∈ s,P) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P h => (hsp P h).ne_zero
  let B := (idealBall K D).filter fun I => supp I = s
  have hb : B ⊆ smoothBall (S ∪ s) D := by
    intro I hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    intro P hp' hd
    apply Finset.mem_union.mpr
    rcases hcover P hp' ((absNorm_le_of_dvd (mem_idealBall.mp hi).1 hd).trans
      (mem_idealBall.mp hi).2) with h|h
    · exact Or.inl h
    · exact Or.inr (he ▸ (show P ∈ supp I from Finset.mem_filter.mpr ⟨h,hd⟩))
  have hdiv (I) (hi : I ∈ B) : (∏ P ∈ s,P) ∣ I := by
    apply prime_product_dvd hsp
    intro P hP
    have hh : P ∈ supp I := (Finset.mem_filter.mp hi).2.symm ▸ hP
    exact (Finset.mem_filter.mp hh).2
  have hh := sum_mult_smoothBall hM hb hdiv
  have hnorm := smoothBall_density (S ∪ s) hunion D
  have he : primeDensity (S ∪ s) = primeDensity S * primeDensity s :=
    Finset.prod_union (Disjoint.mono_right hsub hdis)
  have hw : 0 ≤ ∏ P ∈ s,selCost P :=
    Finset.prod_nonneg fun P h => (selCost_pos (hsp P h)).le
  apply (mul_le_mul_of_nonneg_left hh (primeDensity_pos hs).le).trans
  rw [← selCost_density hsp,show ∀ x y z w : ℝ, x*(y*z*w) = y*(x*z*w) by intros; ring,
    ← he]
  exact mul_le_of_le_one_right hw hnorm

theorem selG_eventually {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A S : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ S, Prime P) → Disjoint S A →
      (∀ P : Ideal O, Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) →
      primeDensity S * (c * Real.log D) ≤ selG A D := by
  filter_upwards [ballReciprocal_lower hc hl] with D h
  intro A S hp hs hd hcover
  exact (mul_le_mul_of_nonneg_left h (primeDensity_pos hs).le).trans
    (selG_lower hp hs hd D hcover)

def selLaw (A B : Finset (Ideal O)) : ℝ :=
  (∏ P ∈ B, 1/(Ideal.absNorm P:ℝ)) * ∏ P ∈ A \ B, (1 - 1/(Ideal.absNorm P:ℝ))

def selMean (A : Finset (Ideal O)) (f : Finset (Ideal O) → ℝ) : ℝ :=
  ∑ B ∈ A.powerset, selLaw A B * f B

def selAtom (P : Ideal O) (B : Finset (Ideal O)) : ℝ :=
  if P ∈ B then -1 else selCost P

def selBasis (d B : Finset (Ideal O)) : ℝ := ∏ P ∈ d, selAtom P B

def selWeight (A : Finset (Ideal O)) (D : ℕ) (B : Finset (Ideal O)) : ℝ :=
  (∑ d ∈ selPack A D, selBasis d B) / selG A D

def selCov (A : Finset (Ideal O)) (D E : ℕ) : ℝ :=
  selMean A fun B => selWeight A D B * selWeight A E B

lemma selLaw_nonneg {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (B : Finset (Ideal O)) :
    0 ≤ selLaw A B :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (primeDensity_pos (A := A \ B) (fun P h => hp P (Finset.mem_sdiff.mp h).1)).le

lemma selMean_one (A : Finset (Ideal O)) : selMean A (fun _ => 1) = 1 := by
  simp only [selMean,selLaw,mul_one]
  rw [← Finset.prod_add]
  simp

lemma selMean_local (A : Finset (Ideal O)) (f g : Ideal O → ℝ) :
    (selMean A fun B => ∏ P ∈ A, if P ∈ B then f P else g P) =
      ∏ P ∈ A, (1/(Ideal.absNorm P:ℝ)*f P + (1-1/(Ideal.absNorm P:ℝ))*g P) := by
  rw [selMean,Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hs := Finset.mem_powerset.mp hB
  rw [selLaw,Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
    ← Finset.sdiff_eq_filter,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  ring

lemma selCost_cancel {P : Ideal O} (hp : Prime P) :
    (1 - 1/(Ideal.absNorm P:ℝ))*selCost P = 1/(Ideal.absNorm P:ℝ) := by
  have hn : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime hp
  have h1 : (0:ℝ) < Ideal.absNorm P-1 := by linarith
  have h0 : (0:ℝ) < Ideal.absNorm P := by linarith
  unfold selCost
  field_simp

private lemma selCost_variance {P : Ideal O} (hp : Prime P) :
    1/(Ideal.absNorm P:ℝ)*(-1 * -1) +
    (1 - 1/(Ideal.absNorm P:ℝ))*(selCost P * selCost P) = selCost P := by
  rw [← mul_assoc (1 - 1/(Ideal.absNorm P:ℝ)), selCost_cancel hp]
  linear_combination -(selCost_cancel hp)

lemma selBasis_orthogonal {A d e : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) (he : e ⊆ A) :
    (selMean A fun B => selBasis d B * selBasis e B) =
    if d = e then ∏ P ∈ d, selCost P else 0 := by
  let f (P : Ideal O) : ℝ := (if P ∈ d then -1 else 1) * (if P ∈ e then -1 else 1)
  let g (P : Ideal O) : ℝ :=
    (if P ∈ d then selCost P else 1) * (if P ∈ e then selCost P else 1)
  have hloc (B : Finset (Ideal O)) : selBasis d B * selBasis e B =
      ∏ P ∈ A, if P ∈ B then f P else g P := by
    rw [selBasis, selBasis, ← Finset.inter_eq_right.mpr hd, ← Finset.inter_eq_right.mpr he,
      ← Finset.prod_ite_mem, ← Finset.prod_ite_mem, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    unfold f g selAtom
    by_cases h : P ∈ B <;> simp [h]
  simp_rw [hloc]
  rw [selMean_local]
  split
  · rename_i hh
    subst e
    rw [← Finset.inter_eq_right.mpr hd, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun P hP => ?_
    by_cases h : P ∈ d
    · simpa only [f,g,h,ite_true] using selCost_variance (hp P hP)
    · simp [f,g,h]
  · rename_i hh
    have hx : ∃ P ∈ A, (P ∈ d ∧ P ∉ e) ∨ (P ∈ e ∧ P ∉ d) := by
      by_contra! hs
      apply hh
      ext P
      exact ⟨fun h => (hs P (hd h)).1 h, fun h => (hs P (he h)).2 h⟩
    obtain ⟨P,hP,h⟩ := hx
    apply Finset.prod_eq_zero hP
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      simp only [f,g,h1,h2,ite_true,ite_false,one_mul,mul_one,selCost_cancel (hp P hP)] <;> ring

lemma selWeight_prime {A B : Finset (Ideal O)} {D : ℕ}
    (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hB : Disjoint A B) :
    selWeight A D B = 1 := by
  have hG : 0 < selG A D := zero_lt_one.trans_le (selG_ge_one hp hD)
  rw [selWeight, div_eq_iff hG.ne', one_mul, selG]
  refine Finset.sum_congr rfl fun d hd => Finset.prod_congr rfl fun P hP => ?_
  have hp' := Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hP
  exact ite_eq_right (Finset.disjoint_left.mp hB hp')

theorem selCov_self {A : Finset (Ideal O)} {D : ℕ} (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) :
    selCov A D D = 1 / selG A D := by
  let g := selG A D
  have hg : 0 < g := zero_lt_one.trans_le (selG_ge_one hp hD)
  let S := selPack A D
  have hs (d) (h : d ∈ S) : d ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have he : selCov A D D =
      (∑ d ∈ S, ∑ e ∈ S, selMean A (fun B => selBasis d B * selBasis e B)) / (g*g) := by
    unfold selCov selWeight selMean
    simp only [div_mul_div_comm]
    simp only [← mul_div_assoc,← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
  have hdiag (d) (hd : d ∈ S) :
      (∑ e ∈ S, selMean A (fun B => selBasis d B * selBasis e B)) =
        ∏ P ∈ d, selCost P := by
    rw [Finset.sum_congr rfl (fun e h => selBasis_orthogonal hp (hs d hd) (hs e h)),
      Finset.sum_ite_eq, ite_eq_left hd]
  rw [he,Finset.sum_congr rfl hdiag]
  change g / (g*g) = 1/g
  field_simp

lemma selCov_abs_le_one {A : Finset (Ideal O)} {D E : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (hE : 1 ≤ E) : |selCov A D E| ≤ 1 := by
  have diag (d) (h : 1 ≤ d) : selCov A d d ≤ 1 := by
    have h₁ := selG_ge_one hp h
    rw [selCov_self hp h]
    exact div_le_one_of_le₀ h₁ (zero_le_one.trans h₁)
  have hs : |selCov A D E| ≤ (selCov A D D + selCov A E E)/2 := by
    unfold selCov selMean
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun B _ => ?_
    rw [abs_mul,abs_of_nonneg (selLaw_nonneg hp _),← mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (selLaw_nonneg hp _)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (selWeight A D B + selWeight A E B)],
      by nlinarith [sq_nonneg (selWeight A D B - selWeight A E B)]⟩
  linarith [diag D hD,diag E hE]

def selEnvelope (A B : Finset (Ideal O)) : ℝ :=
  ∏ P ∈ A, (1 + |selAtom P B|)

lemma selEnvelope_ge_one (A B : Finset (Ideal O)) : 1 ≤ selEnvelope A B :=
  Finset.one_le_prod₀ fun P _ => le_add_of_nonneg_right (abs_nonneg (selAtom P B))

lemma selWeight_abs {A : Finset (Ideal O)} {D : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (B : Finset (Ideal O)) : |selWeight A D B| ≤ selEnvelope A B := by
  have hg := selG_ge_one hp hD
  rw [selWeight,abs_div,abs_of_nonneg (zero_le_one.trans hg)]
  apply (div_le_self (abs_nonneg _) hg).trans
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsub : selPack A D ⊆ A.powerset := Finset.filter_subset _ _
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans_eq
  unfold selEnvelope selBasis
  simp only [add_comm (1:ℝ), Finset.prod_add_one,Finset.abs_prod]

lemma selCost_le_one {P : Ideal O} (hp : Prime P) : selCost P ≤ 1 := by
  have h₂ : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime hp
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma selEnvelope_poly {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    (1+x)^k ≤ 1+((2:ℝ)^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+x)).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := k)))
      (mul_nonneg hx (sub_nonneg.mpr hx'))]

lemma selEnvelope_moment_le {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (k : ℕ) :
    (selMean A fun B => selEnvelope A B ^ k) ≤
      Real.exp ((2:ℝ)^(k+1) * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) := by
  let f (_ : Ideal O) : ℝ := 2^k
  let g (P : Ideal O) := (1+selCost P)^k
  have he (B : Finset (Ideal O)) : selEnvelope A B ^ k =
      ∏ P ∈ A, if P ∈ B then f P else g P := by
    rw [selEnvelope, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun P hP => ?_
    by_cases h : P ∈ B
    · norm_num [selAtom,h,f]
    · simp [selAtom,h,g,abs_of_pos (selCost_pos (hp P hP))]
  simp_rw [he]
  rw [selMean_local,Finset.mul_sum,Real.exp_sum]
  have h₁ (P) (h : P ∈ A) : 0 ≤ 1-1/(Ideal.absNorm P:ℝ) := by
    have h₂ : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hp P h)
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  apply Finset.prod_le_prod₀
  · intro P hP
    have := selCost_pos (hp P hP)
    have := h₁ P hP
    unfold f g
    positivity
  intro P hP
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add (le_refl (1/(Ideal.absNorm P:ℝ) * f P)) (mul_le_mul_of_nonneg_left
    (selEnvelope_poly (selCost_pos (hp P hP)).le (selCost_le_one (hp P hP)) k)
    (h₁ P hP)) |>.trans
  unfold f
  rw [pow_succ]
  have hc := congrArg (fun t : ℝ => ((2:ℝ)^k - 1)*t) (selCost_cancel (hp P hP))
  -- The scalar factor cancels against the mean-zero identity.
  linarith [show 0 ≤ 1/(Ideal.absNorm P:ℝ) by positivity]

theorem prime_reciprocal_le :
    ∀ᶠ R : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp R) →
      (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2 * Real.log R := by
  obtain ⟨C,_,hc⟩ := mertens_all_powers K
  filter_upwards [hc, Real.tendsto_log_atTop.eventually (eventually_ge_atTop C)]
    with R h hh
  intro A hp hA
  apply (prime_weight_transfer hp (fun n => 1/(n:ℝ)) (by intros; positivity)).trans
  have hs : A.image Ideal.absNorm ⊆ Finset.Icc 1 ⌊Real.exp R⌋₊ := by
    intro n hn
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨absNorm_pos (hp P hP).ne_zero,Nat.le_floor (hA P hP)⟩
  simp only [← mul_div_assoc,mul_one]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => div_nonneg (mertensCoeff_nonneg K n) (Nat.cast_nonneg _))).trans
  linarith [(abs_le.mp h).2]

theorem selEnvelope_moment :
    ∀ᶠ R : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp R) → ∀ k : ℕ,
      (selMean A fun B => selEnvelope A B ^ k) ≤ R^(2^(k+2):ℕ) := by
  filter_upwards [prime_reciprocal_le, eventually_gt_atTop (0:ℝ)] with R h hR
  intro A hp hA k
  apply (selEnvelope_moment_le hp k).trans
  rw [← Real.exp_log hR, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow,
    Nat.cast_ofNat,show k+2 = k+1+1 by rfl,pow_succ (2:ℝ) (k+1),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h A hp hA) (by positivity)

def selCentered (A : Finset (Ideal O)) (D E : ℕ) (B : Finset (Ideal O)) :=
  selWeight A D B * selWeight A E B - selCov A D E

def selVariance (A : Finset (Ideal O)) (D E : ℕ) :=
  selMean A fun B => selCentered A D E B ^ 2

lemma selMean_centered (A : Finset (Ideal O)) (D E : ℕ) :
    selMean A (selCentered A D E) = 0 := by
  have h := selMean_one A
  simp only [selMean,mul_one] at h
  simp only [selMean,selCentered,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,h,one_mul,selCov,sub_self]

lemma selVariance_nonneg {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (D E : ℕ) :
    0 ≤ selVariance A D E :=
  Finset.sum_nonneg fun B _ => mul_nonneg (selLaw_nonneg hp B) (sq_nonneg _)

lemma selCentered_abs {A : Finset (Ideal O)} {D E : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (hE : 1 ≤ E) (B : Finset (Ideal O)) :
    |selCentered A D E B| ≤ 2 * selEnvelope A B ^ 2 := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hh := mul_le_mul (selWeight_abs hp hD B) (selWeight_abs hp hE B)
    (abs_nonneg _) (zero_le_one.trans (selEnvelope_ge_one _ _))
  nlinarith [selCov_abs_le_one hp hD hE,selEnvelope_ge_one A B]

lemma selCentered_moment_le {A : Finset (Ideal O)} {D E : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (hE : 1 ≤ E) (k : ℕ) :
    (selMean A fun B => |selCentered A D E B| ^ k) ≤
      2^k * selMean A (fun B => selEnvelope A B ^ (2*k)) := by
  rw [selMean,selMean,Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [mul_left_comm, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (selCentered_abs hp hD hE B) k) (selLaw_nonneg hp B)

lemma selVariance_le {A : Finset (Ideal O)} {D E : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (hE : 1 ≤ E) :
    selVariance A D E ≤ 4 * selMean A (fun B => selEnvelope A B ^ 4) := by
  simpa only [selVariance,sq_abs,show (2:ℝ)^2 = 4 by norm_num] using
    selCentered_moment_le hp hD hE 2

/-- Relative discrepancy on a prescribed finite support of a product of residue spaces. -/
def CRTApprox {Ω P : Type*} (S : Finset Ω) (w : Ω → ℝ) (F : P → Type*)
    [∀ p, Fintype (F p)] (a : Ω → ∀ p, F p) (T : Finset P) (ε : ℝ) : Prop :=
  ∀ y : (p : P) → F p,
    |(∑ x ∈ S, w x * if ∀ p ∈ T, a x p = y p then 1 else 0) -
      ∏ p ∈ T, 1 / (Fintype.card (F p) : ℝ)| ≤
      ε * ∏ p ∈ T, 1 / (Fintype.card (F p) : ℝ)

lemma primeDensity_frozen (m : ℕ) :
    dedekindZeta_residue K * frozenDensityFactor m = (primeDensity (frozenFactors m))⁻¹ := by
  rw [frozenDensityFactor, frozenLevel_norm, frozenLevel_units_card, ← mul_div_assoc,
    mul_div_mul_left _ _ (dedekindZeta_residue_ne_zero K), Nat.cast_prod, Nat.cast_prod,
    primeDensity, ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun P h => ?_
  have h₂ := two_le_absNorm_of_prime (frozenFactor_prime h)
  have hn : (Ideal.absNorm P:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos (frozenFactor_prime h).ne_zero).ne'
  rw [Nat.cast_sub (show 1 ≤ Ideal.absNorm P by omega), Nat.cast_one,
    ← inv_div, show (Ideal.absNorm P:ℝ)-1 = Ideal.absNorm P * (1-1/Ideal.absNorm P)
      by field_simp, mul_div_cancel_left₀ _ hn]

section SplitNorm

variable {D : Finset ℕ} (φ : ∀ p : D, O →+* ZMod p.val)

theorem pairIdeal_absNorm (hp : ∀ p : D, p.val.Prime) (i : D × Bool × Fin 3) :
    Ideal.absNorm (pairIdeal φ i) = i.1.val := by
  let : NeZero i.1.val := ⟨(hp i.1).ne_zero⟩
  have he := RingHom.quotientKerEquivOfSurjective (splitCoord_surjective (hp i.1)
    (splitPair (φ i.1) i.2))
  rw [pairIdeal, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr he.toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

def splitOmitted (D : Finset ℕ) (φ : ∀ p : D, O →+* ZMod p.val) :=
  Finset.univ.image (fun i : D × Fin 3 => pairIdeal φ (i.1,true,i.2))

theorem primeDensity_omitted (hp : ∀ p : D, p.val.Prime) (hp₇ : ∀ p : D, 7 < p.val) :
    primeDensity (splitOmitted D φ) = splitEta D := by
  have hinj : Function.Injective (fun i : D × Fin 3 => pairIdeal φ (i.1,true,i.2)) := by
    intro i j h
    have hi := pairIdeal_injective φ hp hp₇ h
    exact congrArg (fun k : D × Bool × Fin 3 => (k.1,k.2.2)) hi
  rw [primeDensity,splitOmitted,Finset.prod_image hinj.injOn,Fintype.prod_prod_type]
  simp only [pairIdeal_absNorm φ hp,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow,splitEta]
  exact congrArg (fun x : ℝ => x^3) (Finset.prod_attach D (fun p => 1 - 1/(p:ℝ)))

theorem splitOmitted_disjoint {m : ℕ} (hp : ∀ p : D, p.val.Prime)
    (hf : ∀ p : D, ¬p.val ∣ (frozenLevel m).absNorm) :
    Disjoint (frozenFactors m) (splitOmitted D φ) := by
  apply Finset.disjoint_left.mpr
  intro P hP h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  apply hf i.1
  rw [frozenLevel_norm,← pairIdeal_absNorm φ hp (i.1,true,i.2)]
  exact Finset.dvd_prod_of_mem _ hP

theorem primeDensity_actual {m : ℕ} (hp : ∀ p : D, p.val.Prime) (hp₇ : ∀ p : D, 7 < p.val)
    (hf : ∀ p : D, ¬p.val ∣ (frozenLevel m).absNorm) {S : Finset (Ideal O)}
    (hS : frozenFactors m ∪ splitOmitted D φ ⊆ S) :
    primeDensity (S \ (frozenFactors m ∪ splitOmitted D φ)) *
      (primeDensity (frozenFactors m) * splitEta D) = primeDensity S := by
  rw [← primeDensity_omitted φ hp hp₇]
  unfold primeDensity
  rw [← Finset.prod_union (splitOmitted_disjoint φ hp hf),Finset.prod_sdiff hS]

end SplitNorm

theorem selCov_positive {ι : Type*} [Fintype ι] {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (D : ι → ℕ) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * selCov A (D i) (D j) * x j := by
  have hs : 0 ≤ selMean A (fun B => (∑ i,x i * selWeight A (D i) B)^2) :=
    Finset.sum_nonneg fun B _ => mul_nonneg (selLaw_nonneg hp B) (sq_nonneg _)
  apply hs.trans_eq
  simp only [selCov,selMean,sq,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => ?_
  ring

theorem selCov_bound {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A S : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ S, Prime P) → Disjoint S A →
      (∀ P : Ideal O, Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) →
      primeDensity S * (c * Real.log D) * selCov A D D ≤ 1 := by
  filter_upwards [selG_eventually hc hl, eventually_ge_atTop 1] with D h hD
  intro A S hp hs hd hcover
  rw [selCov_self hp hD,← mul_div_assoc,mul_one]
  exact div_le_one_of_le₀ (h A S hp hs hd hcover) (zero_le_one.trans (selG_ge_one hp hD))

end Seven
end
end

-- RealProjection
section
open Finset
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {P X : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)]

lemma realPhase_CRT (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    {T : Finset P} {η : ℝ} (h : CRTApprox S w F a T η) (y : SieveRow F)
    (hy : y ≠ 0) (hs : rowActive F y ⊆ T) :
    ‖∑ x ∈ S, (w x : ℂ) * realPhase F (a x) y‖ ≤ η := by
  let R := (p : T) → F p.val
  let b (x : X) (p : T) := a x p.val
  let f (z : R) := ∏ p : T, y p.val (z p)
  let W := ∏ p ∈ T, 1 / (Fintype.card (F p) : ℝ)
  let c (z : R) := ∑ x ∈ S, w x * if b x = z then 1 else 0
  have hnorm (z : R) : ‖f z‖ = 1 := by simp [f,norm_prod,AddChar.norm_apply]
  have hz : ∑ z : R, f z = 0 := by
    obtain ⟨p,hp⟩ : ∃ p, y p ≠ 0 := by
      by_contra! hzero
      exact hy (funext hzero)
    have hpT := hs ((mem_active F y p).mpr hp)
    rw [show (∑ z : R, f z) = ∏ p : T, ∑ u, y p.val u from
      (Fintype.prod_sum (fun (p : T) (u : F p.val) => y p.val u)).symm]
    exact prod_eq_zero (mem_univ (⟨p,hpT⟩ : T)) (AddChar.sum_eq_zero_iff_ne_zero.mpr hp)
  have hW : (Fintype.card R : ℝ) * W = 1 := by
    unfold R W
    rw [Fintype.card_pi, Nat.cast_prod, ← prod_attach T (fun p => 1 / (Fintype.card (F p) : ℝ))]
    change (∏ p : T, (Fintype.card (F p.val) : ℝ)) * (∏ p : T, 1 / (Fintype.card (F p.val) : ℝ)) = 1
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p _ => mul_one_div_cancel (by positivity)
  have hfb (x : X) : f (b x) = realPhase F (a x) y := by
    refine (prod_attach T (fun p => y p (a x p))).trans ?_
    refine prod_subset (subset_univ _) fun p _ hp => ?_
    have he : y p = 0 := by
      by_contra hne
      exact hp (hs ((mem_active F _ _).mpr hne))
    simp [he]
  have hc (z : R) : |c z - W| ≤ η * W := by
    let t (p : P) : F p := if hp : p ∈ T then z ⟨p,hp⟩ else 0
    have hb (x : X) : (∀ p ∈ T, a x p = t p) ↔ b x = z := by
      constructor
      · intro hx
        funext p
        simpa [b,t,p.property] using hx p.val p.property
      · intro he p hp
        simpa [b,t,hp] using congrFun he ⟨p,hp⟩
    simpa only [hb,c,W] using h t
  have hsum : (∑ z : R, ((c z - W : ℝ) : ℂ) * f z) =
      ∑ x ∈ S, (w x : ℂ) * realPhase F (a x) y := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
    simp only [c, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp [apply_ite Complex.ofReal, mul_ite, ite_mul, hfb]
  rw [← hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z : R, η * W := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hc z
    _ = η := by rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,hW,mul_one]

theorem rowCorrelation_of_CRTApprox (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    {𝒲 : Finset (Finset P)} {η : ℝ}
    (h : ∀ I ∈ 𝒲, ∀ J ∈ 𝒲, CRTApprox S w F a (I ∪ J) η) :
    rowCorrelation F S w a 𝒲 η := by
  intro y hy z hz hyz
  apply realPhase_CRT F S w a (h _ (mem_filter.mp hy).2 _ (mem_filter.mp hz).2) _ (sub_ne_zero.mpr hyz)
  intro p hp
  rw [mem_union,mem_active,mem_active]
  rw [mem_active,Pi.sub_apply] at hp
  by_contra! hn
  exact hp (by rw [hn.1, hn.2, sub_self])

end
end Seven
end

-- RealEnergy
section
open Finset
open scoped Classical BigOperators ComplexConjugate
namespace Seven
noncomputable section

variable {Γ X P : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma fiberWeight_fourierVector (f : Γ → ℂ) (E : Finset (AddChar Γ ℂ)) :
    fiberWeight f E = ∑ ξ, if ξ ∈ E then ‖fourierVector f ξ‖^2 else 0 := by
  rw [fiberWeight, Fintype.expect_eq_sum_div_card, AddChar.card_eq, sum_div]
  refine sum_congr rfl fun ξ _ => ?_
  split
  · rw [fourierVector_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  · rw [zero_div]

lemma fiberWeight_symbol (f : Γ → ℂ) (E : Finset (AddChar Γ ℂ)) :
    fiberWeight f E = ‖realSymbol (fun ξ => if ξ ∈ E then 1 else 0) (fourierVector f)‖^2 := by
  rw [fiberWeight_fourierVector, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun ξ _ => ?_
  by_cases h : ξ ∈ E <;> simp [realSymbol_apply,h]

lemma realHit_avoids {A : Type*} [AddCommGroup A] [Fintype A]
    (π : Γ →+ A) (a : A) (f : Γ → ℂ) (h : ∀ v, π v = a → f v = 0) :
    realHit π a (fourierVector f) = 0 := by
  rw [realHit_vector,fourierVector]
  refine sum_eq_zero fun v _ => ?_
  by_cases he : π v = a
  · rw [ite_eq_left he,h v he,zero_smul]
  · rw [ite_eq_right he,zero_smul]

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
    (π : ∀ p, Γ →+ F p) (d : AddChar Γ ℂ → ℝ) (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)

omit [Fintype P] [Fintype Γ] in
lemma realHit_commute (hφ : FibreConstant F π φ) (p : P) (u : F p) (g : FourierSpace Γ) :
    realHit (π p) u (realSymbol (φ p) g) = realSymbol (φ p) (realHit (π p) u g) := by
  apply PiLp.ext
  intro ξ
  rw [realHit_apply,realSymbol_apply,realHit_apply]
  simp only [realSymbol_apply,hφ p, mul_left_comm (conj _) (↑(φ p ξ):ℂ), ← mul_expect]

lemma actualForm_avoids (hφ : FibreConstant F π φ) (b : X → Γ → ℂ) (x : X)
    (ha : ∀ p v, π p v = a x p → b x v = 0) :
    actualForm F π d c φ a b x = ∑ ξ, d ξ * ‖fourierVector (b x) ξ‖^2 := by
  unfold actualForm
  have h (p : P) : realHit (π p) (a x p) (realSymbol (φ p) (fourierVector (b x))) = 0 := by
    rw [realHit_commute F π φ hφ,realHit_avoids _ _ _ (ha p),map_zero]
  simp [h]

lemma realForm_cut (f : Γ → ℂ) (E : Finset (AddChar Γ ℂ)) (r : ℝ)
    (hcut : ∀ ξ, d ξ ≤ 1 - if ξ ∈ E then r else 0) :
    (∑ ξ, d ξ * ‖fourierVector f ξ‖^2) ≤ (∑ v, ‖f v‖^2) - r * fiberWeight f E := by
  rw [← fourierVector_norm,EuclideanSpace.norm_sq_eq,fiberWeight_fourierVector,mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun ξ _ => (mul_le_mul_of_nonneg_right (hcut ξ) (sq_nonneg _)).trans_eq ?_
  split <;> ring

/-- Uniform signed inverse certificates yield an upper bound for the Fourier
mass of every actual family avoiding the forbidden residues. -/
theorem fiberWeight_mask_upper (hw : ∀ x ∈ S, 0 ≤ w x)
    {𝒲 : Finset (Finset P)} {r B η Δ : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hη : 0 ≤ η) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (hcrt : ∀ I ∈ 𝒲, ∀ J ∈ 𝒲, CRTApprox S w F a (I ∪ J) η)
    (hd : ∀ ξ, -r ≤ d ξ) (hc : 0 ≤ c) (hφ : FibreConstant F π φ)
    (hcert : ∀ l ∈ Set.Icc (-r) 0, ∃ U,
      RowCertificate F π 𝒲 (fun ξ => d ξ - l) c φ (Δ^2) U)
    (D : Finset Γ) (b : X → Γ → ℂ)
    (hs : ∀ x ∈ S, ∀ v, v ∉ D → b x v = 0)
    (hb : ∀ x ∈ S, (∑ v ∈ D, ‖b x v‖^2) ≤ B)
    (ha : ∀ x ∈ S, ∀ p v, π p v = a x p → b x v = 0)
    (E : Finset (AddChar Γ ℂ)) (hcut : ∀ ξ, d ξ ≤ 1 - if ξ ∈ E then r else 0) :
    r * (∑ x ∈ S, w x * fiberWeight (b x) E) ≤
      (∑ x ∈ S, w x * ∑ v, ‖b x v‖^2) + 10*r*B*D.card * (r+1) * Δ * realInflation F S w 𝒲 η := by
  have h := actualForm_lower F π d c φ S w a hw hr hB hη hΔ hΔ'
    (rowCorrelation_of_CRTApprox F S w a hcrt) hd hc hφ hcert D b hs hb
  have h' : (∑ x ∈ S, w x * actualForm F π d c φ a b x) ≤
      (∑ x ∈ S, w x * ∑ v, ‖b x v‖^2) - r * (∑ x ∈ S, w x * fiberWeight (b x) E) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [actualForm_avoids F π d c φ a hφ b x (ha x hx), mul_left_comm r, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (realForm_cut d (b x) E r hcut) (hw x hx)
  linarith only [h.trans h']

end
end Seven
end

-- RealWindow
section
open Finset
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {Γ G : Type*} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup G] [Fintype G]
    (τ : G →+ Γ) (D : Finset G) (f : Γ → ℂ)

def slide (x : Γ) (v : G) : ℂ := if v ∈ D then f (x + τ v) else 0

def boxIndicator (v : G) : ℂ := if v ∈ D then 1 else 0

omit [AddCommGroup G] in
lemma boxIndicator_sq : (∑ v, ‖boxIndicator D v‖^2) = (D.card : ℝ) := by
  rw [← sum_subset (subset_univ D) (show ∀ v ∈ univ, v ∉ D → ‖boxIndicator D v‖^2 = 0
    from fun v _ hv => by simp [boxIndicator,hv])]
  convert sum_const (s:=D) (b:=(1:ℝ)) using 1
  · exact sum_congr rfl fun v hv => by simp [boxIndicator,hv]
  · simp

lemma slide_mass : (∑ x, ∑ v, ‖slide τ D f x v‖^2) =
    (D.card : ℝ) * ∑ x, ‖f x‖^2 := by
  rw [sum_comm, ← sum_subset (subset_univ D)
    (show ∀ v ∈ univ, v ∉ D → (∑ x, ‖slide τ D f x v‖^2) = 0 from
      fun v _ hv => by simp [slide,hv])]
  have he (v : G) (hv : v ∈ D) : (∑ x, ‖slide τ D f x v‖^2) = ∑ x, ‖f x‖^2 :=
    Fintype.sum_equiv (Equiv.addRight (τ v)) _ _ (fun x => by simp [slide,hv])
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

lemma slide_Fourier (ξ : AddChar G ℂ) (χ : AddChar Γ ℂ) :
    fiberFourier (fun x => fiberFourier (slide τ D f x) ξ) χ =
      fiberFourier f χ * fiberFourier (boxIndicator D) (ξ - χ.compAddMonoidHom τ) := by
  unfold fiberFourier
  conv_lhs => simp only [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight (τ v)) _ _ fun x => ?_
  by_cases hv : v ∈ D
  · rw [Equiv.coe_addRight,slide,ite_eq_left hv,boxIndicator,ite_eq_left hv,
      AddChar.sub_apply,AddChar.compAddMonoidHom_apply,AddChar.map_add_eq_mul,
      map_neg,AddChar.map_neg_eq_inv]
    have hn : χ (τ v) ≠ 0 := by
      intro h
      simpa [h] using AddChar.norm_apply χ (τ v)
    field_simp
  · simp [slide,boxIndicator,hv]

def windowKernel (E : Finset (AddChar G ℂ)) (α : AddChar G ℂ) : ℝ :=
  𝔼 ξ, if ξ + α ∈ E then ‖fiberFourier (boxIndicator D) ξ‖^2 else 0

lemma windowKernel_nonneg (E : Finset (AddChar G ℂ)) (α : AddChar G ℂ) :
    0 ≤ windowKernel D E α := expect_nonneg fun _ _ => by split <;> positivity

theorem slide_weight (E : Finset (AddChar G ℂ)) :
    (∑ x, fiberWeight (slide τ D f x) E) =
      𝔼 χ, ‖fiberFourier f χ‖^2 * windowKernel D E (χ.compAddMonoidHom τ) := by
  have he (ξ : AddChar G ℂ) :
      (∑ x, if ξ ∈ E then ‖fiberFourier (slide τ D f x) ξ‖^2 else 0) =
      𝔼 χ, ‖fiberFourier f χ‖^2 *
        if ξ ∈ E then ‖fiberFourier (boxIndicator D) (ξ - χ.compAddMonoidHom τ)‖^2 else 0 := by
    by_cases h : ξ ∈ E
    · simp only [ite_eq_left h]
      rw [← fiber_fourier_parseval (fun x => fiberFourier (slide τ D f x) ξ)]
      simp_rw [slide_Fourier,norm_mul,mul_pow]
    · simp [h]
  unfold fiberWeight
  rw [← expect_sum_comm,expect_congr rfl (fun ξ _ => he ξ),expect_comm]
  refine expect_congr rfl fun χ _ => ?_
  rw [← mul_expect]
  refine congrArg (‖fiberFourier f χ‖^2 * ·) ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (χ.compAddMonoidHom τ)) _ _
    (fun ξ => by rw [Equiv.coe_addRight,add_sub_cancel_right])

theorem slide_weight_lower (E : Finset (AddChar G ℂ)) (H : Finset (AddChar Γ ℂ))
    (B : ℝ) (h : ∀ χ ∈ H, B ≤ windowKernel D E (χ.compAddMonoidHom τ)) :
    B * fiberWeight f H ≤ ∑ x, fiberWeight (slide τ D f x) E := by
  rw [slide_weight,fiberWeight,mul_expect]
  refine expect_le_expect fun χ _ => ?_
  by_cases he : χ ∈ H
  · rw [ite_eq_left he,mul_comm]
    exact mul_le_mul_of_nonneg_left (h χ he) (sq_nonneg _)
  · rw [ite_eq_right he,mul_zero]
    exact mul_nonneg (sq_nonneg _) (windowKernel_nonneg _ _ _)

def windowOverlap (u : G) := D.filter fun v => v + u ∈ D

lemma window_tran (u : G) (ξ : AddChar G ℂ) :
    fiberFourier (fun v => boxIndicator D (v-u) - boxIndicator D v) ξ =
      fiberFourier (boxIndicator D) ξ * (ξ u - 1) := by
  rw [fiberFourier, fiberFourier, mul_sub,mul_one, sum_mul]
  simp_rw [sub_mul,sum_sub_distrib]
  refine congrArg (· - ∑ x, boxIndicator D x * ξ x) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun v => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul, mul_assoc]

theorem window_sq (u : G) :
    (𝔼 ξ : AddChar G ℂ, ‖fiberFourier (boxIndicator D) ξ‖^2 * ‖ξ u - 1‖^2) =
      2 * ((D.card : ℝ) - (windowOverlap D u).card) := by
  have h (v : G) : ‖boxIndicator D (v-u) - boxIndicator D v‖^2 =
      ‖boxIndicator D (v-u)‖^2 + ‖boxIndicator D v‖^2 -
        2 * if v-u ∈ windowOverlap D u then (1:ℝ) else 0 := by
    by_cases hv : v ∈ D <;> by_cases hu : v-u ∈ D <;>
      norm_num [boxIndicator,windowOverlap,hv,hu]
  have ht : (∑ v, ‖boxIndicator D (v-u)‖^2) = ∑ v, ‖boxIndicator D v‖^2 :=
    Fintype.sum_equiv (Equiv.subRight u) _ _ (fun v => rfl)
  have hi : (∑ v, if v-u ∈ windowOverlap D u then (1:ℝ) else 0) =
      ∑ v, if v ∈ windowOverlap D u then (1:ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.subRight u) _ _ (fun v => rfl)
  simp_rw [← mul_pow,← norm_mul,← window_tran]
  rw [fiber_fourier_parseval]
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,ht,boxIndicator_sq,← mul_sum,hi,← sum_filter]
  simp [sub_eq_add_neg,two_mul]
  ring

end
end Seven
end

-- RealLeak
section
open Finset
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {Γ G ι : Type*} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup G] [Fintype G]
    (D : Finset G) (s : Finset ι) (u : ι → G)

theorem windowKernel_lower (E : Finset (AddChar G ℂ)) (α : AddChar G ℂ)
    {a : ℝ} (ha : 0 < a) (hs : s.Nonempty)
    (h : ∀ ξ : AddChar G ℂ, ξ + α ∉ E → a * s.card ≤ ∑ i ∈ s, ‖ξ (u i) - 1‖^2)
    (ho : ∀ i ∈ s, 2 * ((D.card : ℝ) - (windowOverlap D (u i)).card) ≤ a * D.card / 2) :
    (D.card : ℝ)/2 ≤ windowKernel D E α := by
  let w (ξ : AddChar G ℂ) := ‖fiberFourier (boxIndicator D) ξ‖^2
  have hw : (𝔼 ξ, w ξ) = (D.card : ℝ) :=
    (fiber_fourier_parseval _).trans (boxIndicator_sq D)
  have hp (ξ : AddChar G ℂ) : a * s.card * w ξ ≤
      a * s.card * (if ξ + α ∈ E then w ξ else 0) +
        ∑ i ∈ s, w ξ * ‖ξ (u i) - 1‖^2 := by
    have hn : 0 ≤ w ξ := sq_nonneg _
    by_cases he : ξ + α ∈ E
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg hn (sq_nonneg _))
    · rw [ite_eq_right he,mul_zero,zero_add,← mul_sum,mul_comm]
      exact mul_le_mul_of_nonneg_left (h ξ he) hn
  have he := expect_le_expect (s:=univ) fun ξ _ => hp ξ
  rw [← mul_expect,hw,expect_add_distrib,← mul_expect,expect_sum_comm] at he
  have hsum := sum_le_sum fun i hi => (window_sq D (u i)).trans_le (ho i hi)
  rw [sum_const,nsmul_eq_mul] at hsum
  have hp' : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_left _ (mul_pos ha hp')
  change a * s.card * (D.card : ℝ) ≤ a * s.card * windowKernel D E α + _ at he
  unfold w at he
  linarith only [he,hsum]

lemma window_loss (b : ι → ℂ) (α ξ : AddChar G ℂ) {a : ℝ}
    (ha : 0 < a) (hs : s.Nonempty)
    (hb : (∑ i ∈ s, ‖b i‖^2) ≤ 3 * s.card / 2)
    (hh : 4*a*s.card ≤ ‖∑ i ∈ s, b i * α (u i)‖)
    (hl : ‖∑ i ∈ s, b i * (ξ + α) (u i)‖ < 2*a*s.card) :
    a^2*s.card ≤ ∑ i ∈ s, ‖ξ (u i) - 1‖^2 := by
  let w := ∑ i ∈ s, b i * α (u i)
  let v := ∑ i ∈ s, b i * (ξ + α) (u i)
  have hr : ‖v-w‖ ≤ ∑ i ∈ s, ‖b i‖ * ‖ξ (u i) - 1‖ := by
    unfold v w
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [AddChar.add_apply,show b i * (ξ (u i) * α (u i)) - b i * α (u i) =
        b i * (ξ (u i)-1) * α (u i) by ring,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
  have h₀ : 2*a*s.card ≤ ∑ i ∈ s, ‖b i‖ * ‖ξ (u i) - 1‖ := by
    have h₁ := norm_sub_le v (v-w)
    rw [sub_sub_cancel] at h₁
    change 4*a*s.card ≤ ‖w‖ at hh
    change ‖v‖ < 2*a*s.card at hl
    linarith only [h₁,hl,hh,hr]
  have h₂ := (pow_le_pow_left₀ (by positivity) h₀ 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖b i‖) (fun i => ‖ξ (u i) - 1‖))
  have hp' : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hb (sum_nonneg fun i _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ hp'
  nlinarith only [h₃, sq_nonneg (a * (s.card : ℝ))]

end
end Seven
end

-- CubeCRT
section
open NumberField CMGold Finset
open scoped Classical BigOperators
namespace Seven
noncomputable section

lemma short_remainder {d : O} (hd : d ≠ 0) (x : O) :
    ∃ r : O, d ∣ x - r ∧ ht r ≤ geoConst K * ht d := by
  let n := nrm d
  have hn : 0 < n := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  obtain ⟨b,hb⟩ := dvd_natCast_nrm d
  change (n:O) = d * b at hb
  let a := qModMk (n:O) (b*x)
  let y := qRepNat K hn a
  have hy : ht y ≤ n := ht_qRepNat_le K hn a
  have hdv : (n:O) ∣ b*x-y := qModMk_eq_iff.mp (qModMk_qRepNat K hn a).symm
  obtain ⟨q,hq⟩ := hdv
  refine ⟨x-d*q, by rw [sub_sub_cancel]; exact dvd_mul_right _ _, ?_⟩
  have he : (n:ℤ) • (x-d*q) = d * y := by
    rw [zsmul_eq_mul,Int.cast_natCast,show y = b*x - (n:O)*q by rw [← hq,sub_sub_cancel]]
    rw [hb]
    ring
  have hh := (ht_mul_le d y).trans (mul_le_mul_of_nonneg_left hy
    (mul_nonneg (geoConst_pos K).le (ht_nonneg d)))
  rw [← he,ht_zsmul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),mul_comm _ (n:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem small_representative (τ : O →+ G) (hs : Function.Surjective τ)
    (hm : ∀ a, τ a = 0 → ∀ b, τ (a*b) = 0) {H : ℕ}
    (hc : Fintype.card G < H^6) (g : G) :
    ∃ r : O, τ r = g ∧ ht r ≤ geoConst K * H := by
  let C := coneCell H 0
  have h1 : ¬ Set.InjOn τ (↑C) := by
    intro h
    have he := card_le_univ (C.image τ)
    rw [card_image_of_injOn h, show C.card = H^6 from coneCell_card _ _] at he
    exact hc.not_ge he
  unfold Set.InjOn at h1
  push Not at h1
  obtain ⟨a,ha,b,hb,he,hne⟩ := h1
  obtain ⟨x,rfl⟩ := hs g
  obtain ⟨r,⟨z,hz⟩,hr⟩ := short_remainder (sub_ne_zero.mpr hne) x
  refine ⟨r,?_,hr.trans (mul_le_mul_of_nonneg_left (coneCell_ht ha hb) (geoConst_pos K).le)⟩
  have hk : τ (x-r) = 0 := by rw [hz,hm _ (by rw [map_sub,he,sub_self])]
  rw [map_sub] at hk
  exact (sub_eq_zero.mp hk).symm

def cubeBase (n : ℕ) := coneCell n 0

lemma cube_mem (n : ℕ) (x : O) :
    x ∈ cubeBase n ↔ ∀ i, 0 ≤ coord x i ∧ coord x i < (n:ℤ) := by
  simp [cubeBase,coneCell_mem]

lemma cube_card (n : ℕ) : (cubeBase n).card = n^6 := coneCell_card n _

def cubeBias (B : ℕ) : O :=
  (RingOfIntegers.basis K).equivFun.symm fun _ => (B:ℤ)

lemma coord_cubeBias (B : ℕ) (i : Idx K) : coord (cubeBias B) i = B := by
  change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma cube_overlap {n B : ℕ} {a : O} (ha : ht a ≤ B) {x : O}
    (hx : x ∈ cubeBase (n-2*B)) :
    x + cubeBias B ∈ cubeBase n ∧ x + cubeBias B + a ∈ cubeBase n := by
  have hi (i : Idx K) : -(B:ℤ) ≤ coord a i ∧ coord a i ≤ (B:ℤ) := by
    have h := (ht_le_iff (by positivity)).mp ha i
    rw [← abs_le]
    exact_mod_cast h
  constructor <;> rw [cube_mem] <;> intro i <;>
    simp only [coord_add,coord_cubeBias] <;>
    have := (cube_mem _ _).mp hx i <;> specialize hi i <;> omega


lemma sum_omitted {α : Type*} (s t : Finset α) (f : α → ℝ) {L : ℝ}
    (hf : ∀ x, |f x| ≤ L) (hs : s ⊆ t) :
    |(∑ x ∈ t, f x) - ∑ x ∈ s, f x| ≤ ((t.card:ℝ) - s.card) * L := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans_eq ?_)
  rw [sum_const,card_sdiff_of_subset hs,nsmul_eq_mul,Nat.cast_sub (card_le_card hs)]

lemma sum_compare {α : Type*} (s t : Finset α) (f g : α → ℝ) {L : ℝ}
    (hf : ∀ x, |f x| ≤ L) (hg : ∀ x, |g x| ≤ L)
    (e d : α ↪ α) (he : s.map e ⊆ t) (hd : s.map d ⊆ t)
    (h : ∀ x ∈ s, f (e x) = g (d x)) :
    |(∑ x ∈ t, f x) - ∑ x ∈ t, g x| ≤ 2 * ((t.card:ℝ) - s.card) * L := by
  have h1 := sum_omitted _ _ _ hf he
  have h2 := sum_omitted _ _ _ hg hd
  rw [sum_map,card_map,sum_congr rfl h] at h1
  rw [sum_map,card_map,abs_sub_comm] at h2
  apply (abs_sub_le _ (∑ x ∈ s, g (d x)) _).trans
  exact (add_le_add h1 h2).trans_eq (by ring)

lemma cube_translate {n B : ℕ} {a : O} (ha : ht a ≤ B) {L : ℝ}
    (f : O → ℝ) (hf : ∀ x, |f x| ≤ L) :
    |(∑ x ∈ cubeBase n, f (x+a)) - ∑ x ∈ cubeBase n, f x| ≤
      2 * ((n:ℝ)^6 - ((n-2*B:ℕ):ℝ)^6) * L := by
  let e := (Equiv.addRight (cubeBias B)).toEmbedding
  let d := (Equiv.addRight (cubeBias B + a)).toEmbedding
  have he : (cubeBase (n-2*B)).map e ⊆ cubeBase n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (cube_overlap ha hx).1
  have hd : (cubeBase (n-2*B)).map d ⊆ cubeBase n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change x + (cubeBias B + a) ∈ cubeBase n
    rw [← add_assoc]
    exact (cube_overlap ha hx).2
  have hh := sum_compare _ _ (fun x => f (x+a)) f (fun _ => hf _) hf e d he hd
    (fun x _ => congrArg f (add_assoc x (cubeBias B) a))
  simpa only [cube_card,Nat.cast_pow] using hh


abbrev CubeSample (n : ℕ) := ↥(cubeBase n)

def cubeLoss (n B : ℕ) : ℝ :=
  2 * ((n:ℝ)^6 - ((n-2*B:ℕ):ℝ)^6) / (n:ℝ)^6

lemma cubeLoss_nonneg (n B : ℕ) : 0 ≤ cubeLoss n B := by
  have h : ((n-2*B:ℕ):ℝ)^6 ≤ (n:ℝ)^6 := by gcongr; exact Nat.sub_le _ _
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (by positivity)

def cubeAverage (τ : O →+ G) (n : ℕ) (f : G → ℝ) (y : G) :=
  𝔼 x : CubeSample n, f (τ (x : O) + y)

omit [Fintype G] in
lemma cube_average_eq (τ : O →+ G) (n : ℕ) (f : G → ℝ) (y : G) :
    cubeAverage τ n f y = (∑ x ∈ cubeBase n, f (τ x + y)) / (n:ℝ)^6 := by
  unfold cubeAverage
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe,cube_card,Nat.cast_pow]
  congr 1
  exact Finset.sum_attach (cubeBase n) (fun x => f (τ x + y))

lemma cube_mean_zero (τ : O →+ G) (n : ℕ) {f : G → ℝ} (hf : ∑ y, f y = 0) :
    ∑ y, cubeAverage τ n f y = 0 := by
  have he (x : CubeSample n) : (∑ y, f (τ (x:O) + y)) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft _) f).trans hf
  simp only [cubeAverage,← expect_sum_comm,he,expect_const_zero]

lemma mean_zero_abs {f : G → ℝ} (hf : ∑ y, f y = 0) (x : G) {L : ℝ}
    (h : ∀ y, |f y - f x| ≤ L) : |f x| ≤ L := by
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun y _ => h y)
  rw [sum_sub_distrib,hf,zero_sub,abs_neg,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

theorem cube_contract (τ : O →+ G) {n B : ℕ}
    (hr : ∀ g, ∃ r, τ r = g ∧ ht r ≤ B)
    {L : ℝ} {f : G → ℝ} (hf : ∑ y, f y = 0) (hL : ∀ y, |f y| ≤ L) (y : G) :
    |cubeAverage τ n f y| ≤ cubeLoss n B * L := by
  apply mean_zero_abs (cube_mean_zero τ n hf)
  intro z
  obtain ⟨a,ha,hb⟩ := hr (z-y)
  have hh := cube_translate (n := n) hb (fun x => f (τ x + y)) (fun _ => hL _)
  simp only [map_add,ha,add_assoc,sub_add_cancel] at hh
  rw [cube_average_eq,cube_average_eq,← sub_div,abs_div,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (n:ℝ)^6),cubeLoss,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (by positivity)


abbrev CubeDraw (n k : ℕ) := Fin k → CubeSample n

def cubeSum {n k : ℕ} (x : CubeDraw n k) : O := ∑ i, (x i : O)

def cubeMix (τ : O →+ G) (n k : ℕ) (f : G → ℝ) (y : G) :=
  𝔼 x : CubeDraw n k, f (τ (cubeSum x) + y)

omit [Fintype G] in
lemma cubeMix_zero (τ : O →+ G) (n : ℕ) (f : G → ℝ) :
    cubeMix τ n 0 f = f := by
  funext y
  simp [cubeMix,cubeSum]

omit [Fintype G] in
lemma cubeMix_succ (τ : O →+ G) (n k : ℕ) (f : G → ℝ) :
    cubeMix τ n (k+1) f = cubeAverage τ n (cubeMix τ n k f) := by
  funext y
  unfold cubeAverage cubeMix
  rw [← expect_product',univ_product_univ]
  symm
  refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => CubeSample n)) _ _ fun z => ?_
  simp only [Fin.consEquiv_apply,cubeSum,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,map_add]
  congr 1
  abel

theorem cube_mixing (τ : O →+ G) {n B : ℕ}
    (hr : ∀ g, ∃ r, τ r = g ∧ ht r ≤ B)
    {f : G → ℝ} (hf : ∑ y, f y = 0) (hL : ∀ y, |f y| ≤ 1) (k : ℕ) :
    (∑ y, cubeMix τ n k f y) = 0 ∧ ∀ y, |cubeMix τ n k f y| ≤ cubeLoss n B ^ k := by
  induction k with
  | zero => rw [cubeMix_zero,pow_zero]; exact ⟨hf,hL⟩
  | succ k ih =>
    rw [cubeMix_succ,pow_succ']
    exact ⟨cube_mean_zero τ n ih.1,cube_contract τ hr ih.1 ih.2⟩

lemma cubeSample_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (CubeSample n) := by
  have he : 0 < (cubeBase n).card := by rw [cube_card]; positivity
  exact (card_pos.mp he).to_subtype

theorem cube_uniform (τ : O →+ G) (hs : Function.Surjective τ)
    (hm : ∀ a, τ a = 0 → ∀ b, τ (a*b) = 0) {H n B : ℕ}
    (hc : Fintype.card G < H^6) (hn : 0 < n) (hb : geoConst K * H ≤ B)
    (k : ℕ) (y z : G) :
    |(𝔼 x : CubeDraw n k, if τ (cubeSum x) + y = z then (1:ℝ) else 0) -
      1 / (Fintype.card G:ℝ)| ≤ cubeLoss n B ^ k := by
  have hr (g : G) : ∃ r, τ r = g ∧ ht r ≤ B := by
    obtain ⟨r,h1,h2⟩ := small_representative τ hs hm hc g
    exact ⟨r,h1,h2.trans hb⟩
  let f (w : G) : ℝ := (if w = z then 1 else 0) - 1 / Fintype.card G
  have hq : 0 < (Fintype.card G:ℝ) := by positivity
  have hf : ∑ w, f w = 0 := by
    simp only [f,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    ring
  have hL (w) : |f w| ≤ 1 := by
    have h1 : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h2 : 1 / (Fintype.card G:ℝ) ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using h1)
    have h3 : (0:ℝ) ≤ 1 / Fintype.card G := by positivity
    unfold f
    rw [abs_le]
    split <;> constructor <;> linarith only [h2,h3]
  have : Nonempty (CubeSample n) := cubeSample_nonempty hn
  have hh := (cube_mixing τ (n := n) hr hf hL k).2 y
  simpa only [cubeMix,f,expect_sub_distrib,Fintype.expect_const] using hh


lemma cubeLoss_le (n B : ℕ) (hn : 0 < n) :
    cubeLoss n B ≤ 24 * B / n := by
  have hh : 0 < (n:ℝ) := by positivity
  let r : ℝ := ((n-2*B:ℕ):ℝ)
  have h1 : r ≤ n := by unfold r; exact_mod_cast Nat.sub_le _ _
  have h2 : (n:ℝ) ≤ r + 2*B := by unfold r; exact_mod_cast (by omega : n ≤ n-2*B + 2*B)
  have hr : 0 ≤ r := by unfold r; positivity
  have hs (j : ℕ) : (n:ℝ)^(j+1) - r^(j+1) ≤ (j+1:ℝ)*n^j*(2*B) := by
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      have hb := mul_le_mul_of_nonneg_left ih hh.le
      have he := mul_le_mul (show (n:ℝ) - r ≤ 2*B by linarith)
        (pow_le_pow_left₀ hr h1 (j+1)) (by positivity) (by positivity)
      push_cast
      simp only [pow_succ] at hb he ⊢
      linarith only [hb,he]
  have ht : (n:ℝ)^6 - r^6 ≤ 6*(n:ℝ)^5*(2*B) := by
    have hj := hs 5
    norm_num at hj
    exact sub_le_iff_le_add.mpr hj
  unfold cubeLoss
  rw [div_le_div_iff₀ (by positivity) hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2)) hh.le).trans_eq (by ring)

lemma cubeSum_bound {n k : ℕ} (x : CubeDraw n k) : ht (cubeSum x) ≤ k * (n:ℝ) := by
  have hh (i : Fin k) : ht (x i : O) ≤ n := by
    have hn := (card_pos.mpr (show (cubeBase n).Nonempty from ⟨_,(x i).property⟩))
    rw [cube_card] at hn
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hz : (0:O) ∈ cubeBase n := (cube_mem n 0).mpr (by simp [coord,hp])
    simpa using coneCell_ht (h := n) (n := 0) (x i).property hz
  have he : ∀ S : Finset (Fin k), ht (∑ i ∈ S, (x i:O)) ≤ S.card * (n:ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [ht_zero]
    | @insert i S hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (ht_add_le _ _).trans ((add_le_add (hh i) ih).trans_eq (by ring))
  simpa [cubeSum] using he univ

end
end Seven
end

-- CubeModel
section
open NumberField CMGold Finset
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {P Ω : Type*} (F : P → Type*) [∀ p, Fintype (F p)]
    (I : Finset P) (J : I → Ideal O)

def cubeMap : O →+ ((p : I) → O ⧸ J p) where
  toFun x p := Ideal.Quotient.mk (J p) x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma cubeMap_surj (hc : Pairwise (Function.onFun IsCoprime J)) :
    Function.Surjective (cubeMap I J) := by
  intro z
  obtain ⟨y,hy⟩ := Ideal.pi_quotient_surjective hc z
  exact ⟨y,funext hy⟩

lemma cubeMap_mul (x : O) (hx : cubeMap I J x = 0) (y : O) : cubeMap I J (x*y) = 0 := by
  funext p
  change Ideal.Quotient.mk _ _ = 0
  rw [map_mul,show Ideal.Quotient.mk (J p) x = 0 from congrFun hx p,zero_mul]

def crtMass : ℝ := ∏ p ∈ I, 1 / (Fintype.card (F p):ℝ)

lemma cubeMap_card [∀ p, Fintype (O ⧸ J p)] (e : ∀ p : I, O ⧸ J p ≃ F p) :
    Fintype.card ((p : I) → O ⧸ J p) = ∏ p ∈ I, Fintype.card (F p) := by
  rw [Fintype.card_pi,← prod_attach I (fun p => Fintype.card (F p))]
  exact prod_congr rfl fun p _ => Fintype.card_congr (e p)

lemma crtMass_eq : crtMass F I = 1 / ((∏ p ∈ I, Fintype.card (F p) : ℕ) : ℝ) := by
  rw [crtMass,prod_div_distrib,prod_const_one,Nat.cast_prod]

set_option maxHeartbeats 700000 in
theorem cube_approx (hc : Pairwise (Function.onFun IsCoprime J))
    {n k B H : ℕ} (hn : 0 < n) (hb : geoConst K * H ≤ B)
    (hq : (∏ p ∈ I, Fintype.card (F p)) < H^6)
    (a : CubeDraw n k → ∀ p, F p)
    (e : ∀ p : I, (O ⧸ J p) ≃ F p)
    (ha : ∀ x, ∀ p : I, a x p = e p (Ideal.Quotient.mk _ (cubeSum x)))
    (y : ∀ p, F p) :
    |(𝔼 x : CubeDraw n k, if ∀ p ∈ I, a x p = y p then (1:ℝ) else 0) - crtMass F I| ≤
      (24*B / (n:ℝ))^k := by
  let _ : ∀ p, Fintype (O ⧸ J p) := fun p => Fintype.ofEquiv (F p) (e p).symm
  let z (p : I) := (e p).symm (y p)
  have h1 := cubeMap_card F I J e
  have he (x : CubeDraw n k) :
      (∀ p ∈ I, a x p = y p) ↔ cubeMap I J (cubeSum x) + 0 = z := by
    rw [add_zero, funext_iff]
    constructor
    · intro h p
      exact (e p).eq_symm_apply.mpr ((ha x p).symm.trans (h p p.property))
    intro h p hp
    rw [ha x ⟨p,hp⟩]
    exact (e ⟨p,hp⟩).eq_symm_apply.mp (h ⟨p,hp⟩)
  have ht := cube_uniform (cubeMap I J) (cubeMap_surj I J hc) (cubeMap_mul I J)
    (h1.trans_lt hq) hn hb k 0 z
  have he' (x : CubeDraw n k) :
      (if ∀ p ∈ I, a x p = y p then (1:ℝ) else 0) =
        @ite ℝ (cubeMap I J (cubeSum x) + 0 = z) (Classical.propDecidable _) 1 0 := by
    by_cases h : ∀ p ∈ I, a x p = y p
    · rw [ite_eq_left h, ite_eq_left ((he x).mp h)]
    rw [ite_eq_right h, ite_eq_right (mt (he x).mpr h)]
  simp_rw [he',crtMass_eq]
  rw [h1] at ht
  exact ht.trans (pow_le_pow_left₀ (cubeLoss_nonneg n B) (cubeLoss_le n B hn) k)


def cubeWeight {n k : ℕ} (w : Ω → ℝ) (u : Ω × CubeDraw n k) :=
  w u.1 / (Fintype.card (CubeDraw n k):ℝ)

lemma cubeWeight_sum {n k : ℕ} (S : Finset Ω) (w : Ω → ℝ) (f : Ω × CubeDraw n k → ℝ) :
    (∑ x ∈ S ×ˢ univ, cubeWeight w x * f x) = ∑ a ∈ S, w a * 𝔼 r, f (a,r) := by
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  simp only [cubeWeight,Fintype.expect_eq_sum_div_card,← mul_sum]
  ring

lemma cubeWeight_total (S : Finset Ω) (w : Ω → ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ x ∈ S ×ˢ (univ : Finset (CubeDraw n k)), cubeWeight w x) = ∑ x ∈ S, w x := by
  have : Nonempty (CubeSample n) := cubeSample_nonempty hn
  simpa using cubeWeight_sum S w (fun _ : Ω × CubeDraw n k => (1:ℝ))

set_option maxHeartbeats 500000 in
theorem cube_CRTApprox (hc : Pairwise (Function.onFun IsCoprime J))
    {n k B H : ℕ} (hn : 0 < n) (hb : geoConst K * H ≤ B)
    (hq : (∏ p ∈ I, Fintype.card (F p)) < H^6)
    {η : ℝ} (hη : (24*B / (n:ℝ))^k * (H:ℝ)^6 ≤ η)
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (h1 : ∑ x ∈ S, w x = 1)
    (a : Ω × CubeDraw n k → ∀ p, F p)
    (e : Ω → ∀ p : I, (O ⧸ J p) ≃ F p)
    (ha : ∀ x ∈ S, ∀ r, ∀ p : I, a (x,r) p = e x p (Ideal.Quotient.mk _ (cubeSum r))) :
    CRTApprox (S ×ˢ univ) (cubeWeight w) F a I η := by
  intro y
  let W := crtMass F I
  let f (x : Ω × CubeDraw n k) : ℝ := if ∀ p ∈ I, a x p = y p then 1 else 0
  let D := (24*B / (n:ℝ))^k
  have he : (∑ x ∈ S ×ˢ univ, cubeWeight w x * f x) - W =
      ∑ x ∈ S, w x * ((𝔼 r, f (x,r)) - W) := by
    simp only [cubeWeight_sum,mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul]
  change |(∑ x ∈ S ×ˢ univ, cubeWeight w x * f x) - W| ≤ η * W
  rw [he]
  have hu : |∑ x ∈ S, w x * ((𝔼 r, f (x,r)) - W)| ≤ D := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht : ∑ x ∈ S, w x * D = D := by rw [← sum_mul,h1,one_mul]
    apply le_trans _ ht.le
    refine sum_le_sum fun x hx => ?_
    rw [abs_mul,abs_of_nonneg (hw x hx)]
    exact mul_le_mul_of_nonneg_left (cube_approx F I J hc hn hb hq
      (fun r => a (x,r)) (e x) (ha x hx) y) (hw x hx)
  have hp : 0 < ((∏ p ∈ I, Fintype.card (F p) : ℕ):ℝ) := by
    have ht (p : I) : 0 < Fintype.card (F p.val) :=
      Fintype.card_pos_iff.mpr ⟨y p⟩
    exact_mod_cast (prod_pos (fun p h => ht ⟨p,h⟩) : 0 < ∏ p ∈ I, Fintype.card (F p))
  apply hu.trans
  rw [show W = _ from crtMass_eq F I,mul_one_div,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hq.le) (by unfold D; positivity)).trans hη

end
end Seven
end

-- RealCube
section
open Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

def slideCell (h d : ℕ) (n : ConeIndex) : Finset O :=
  (Fintype.piFinset fun i : Idx K => Ico (n i * h - d) (n i * h + h + d)).image
    (RingOfIntegers.basis K).equivFun.symm

lemma slideCell_mem {h d : ℕ} {n : ConeIndex} {x : O} :
    x ∈ slideCell h d n ↔ ∀ i, n i*h - d ≤ coord x i ∧ coord x i < n i*h+h+d := by
  rw [slideCell,mem_image]
  simp only [LinearEquiv.symm_apply_eq,exists_eq_right,Fintype.mem_piFinset,mem_Ico]
  rfl

lemma slideCell_card (h d : ℕ) (n : ConeIndex) :
    (slideCell h d n).card = (h + 2*d)^6 := by
  rw [slideCell,card_image_of_injective _ (LinearEquiv.injective _), Fintype.card_piFinset]
  have hc : Fintype.card (Idx K) = 6 := (deg_eq K).trans cone_degree
  have he (i : Idx K) : n i*h + h + d - (n i*h - d) = ((h + 2*d : ℕ) : ℤ) := by omega
  simp [Int.card_Ico,he,hc]
  omega

lemma slideCell_sub {h d a : ℕ} {n : ConeIndex} {x y : O}
    (hx : x ∈ slideCell h d n) (hy : ht y ≤ a) : x-y ∈ slideCell h (d+a) n := by
  rw [slideCell_mem] at hx ⊢
  intro i
  specialize hx i
  have hb : |coord y i| ≤ (a : ℤ) := by
    exact_mod_cast (ht_le_iff (by positivity)).mp hy i
  rw [coord_sub]
  rw [abs_le] at hb
  omega

lemma slideCell_base {h d : ℕ} {n : ConeIndex} {x v : O}
    (hx : x ∈ coneCell h n) (hv : v ∈ cubeBase d) : x-v ∈ slideCell h d n := by
  rw [slideCell_mem]
  intro i
  have hp := coneCell_mem.mp hx i
  have hq := (cube_mem _ _).mp hv i
  rw [coord_sub]
  omega

lemma slideCell_inj {h d n : ℕ} (b : ConeIndex) (hn : h + 2*d < n) :
    Set.InjOn (gridMap n) (↑(slideCell h d b) : Set O) := by
  intro x hx y hy he
  apply gridMap_eq_of_ht _ he
  refine lt_of_le_of_lt (b := ((h + 2*d:ℕ):ℝ)) ?_ (by exact_mod_cast hn)
  refine (ht_le_iff (by positivity)).mpr fun i => ?_
  have h₁ := slideCell_mem.mp hx i
  have h₂ := slideCell_mem.mp hy i
  rw [coord_sub]
  exact_mod_cast (show |coord x i - coord y i| ≤ ((h + 2*d:ℕ):ℤ) by rw [abs_le]; omega)

namespace ConeSelection
variable {d N n B : ℕ}

def gridDown (h : principalGrid N ≤ principalGrid n) : Γ N →+ Γ n :=
  (Ideal.Quotient.factor h).toAddMonoidHom

lemma gridDown_mk (h : principalGrid N ≤ principalGrid n) (x : O) :
    gridDown h (gridMap N x) = gridMap n x := rfl

def slideBox (N d : ℕ) := (cubeBase d).image (gridMap N)

lemma cube_inj (hd : d < N) : Set.InjOn (gridMap N) (↑(cubeBase d) : Set O) :=
  fun _ hx _ hy he => gridMap_eq_of_ht
    (lt_of_le_of_lt (coneCell_ht hx hy) (by exact_mod_cast hd)) he

lemma slideBox_card (hd : d < N) : (slideBox N d).card = d^6 := by
  rw [slideBox,card_image_of_injOn (cube_inj hd),cube_card]

lemma slideBox_overlap (hd : d < N) {x : O} (hx : ht x ≤ B) :
    (d-2*B)^6 ≤ (windowOverlap (slideBox N d) (gridMap N x)).card := by
  have hi : Set.InjOn (fun t => gridMap N (t + cubeBias B)) (↑(cubeBase (d-2*B)) : Set O) := by
    intro a ha b hb he
    exact add_right_cancel (cube_inj hd (cube_overlap hx ha).1 (cube_overlap hx hb).1 he)
  rw [← cube_card,← card_image_of_injOn hi]
  refine card_le_card fun y hy => ?_
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨h₁,h₂⟩ := cube_overlap hx ht
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,h₁,rfl⟩,mem_image.mpr ⟨_,h₂,map_add _ _ _⟩⟩

lemma slideBox_error (hd : d < N) (hd' : 0 < d) {x : O} (hx : ht x ≤ B)
    {a : ℝ} (ha : 24 * (B:ℝ) / d ≤ a^2 / 2) :
    2 * (((slideBox N d).card : ℝ) - (windowOverlap (slideBox N d) (gridMap N x)).card)
      ≤ a^2 * (slideBox N d).card / 2 := by
  have h₁ : (((d-2*B:ℕ):ℝ)^6) ≤ (windowOverlap (slideBox N d) (gridMap N x)).card := by
    exact_mod_cast slideBox_overlap hd hx
  have h₂ := (cubeLoss_le d B hd').trans ha
  rw [cubeLoss, div_le_iff₀ (by positivity)] at h₂
  rw [slideBox_card hd,Nat.cast_pow]
  linarith only [h₁,h₂]

variable [Fintype (Γ n)] [Fintype (Γ N)]

theorem slide_table (hl : principalGrid N ≤ principalGrid n)
    (hd : d < N) (hd' : 0 < d) {a : ℝ} (ha : 0 < a) (he : 24 * (B:ℝ) / d ≤ a^2 / 2)
    (m T : ℕ) (z : O) (hz : ∀ i ∈ unitSquare m T, ht (unitFrequency m z i) ≤ B)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ)
    (hu : ∀ r ∈ s, ∑ i ∈ unitSquare m T, ‖u r i‖^2 ≤ 3 * (unitSquare m T).card / 2)
    (f : Γ n → ℂ) :
    ((slideBox N d).card : ℝ) / 2 * fiberWeight f (tableEvent n z m T s u (4*a)) ≤
      ∑ x, fiberWeight (slide (gridDown hl) (slideBox N d) f x)
        (tableEvent N z m T s u (2*a)) := by
  refine slide_weight_lower _ _ _ _ _ _ fun χ hχ => ?_
  obtain ⟨r,hr,hχ⟩ := (mem_filter.mp hχ).2
  have hs : (unitSquare m T).Nonempty := card_pos.mp (by rw [unitSquare_card]; positivity)
  refine windowKernel_lower _ (unitSquare m T) (unitQ (gridMap N) m z) _ _
    (sq_pos_of_pos ha) hs ?_ (fun i hi => slideBox_error hd hd' (hz i hi) he)
  intro ξ hξ
  refine window_loss _ _ (u r) (χ.compAddMonoidHom (gridDown hl)) ξ ha hs (hu r hr) ?_ ?_
  · simpa only [unitQ,AddChar.compAddMonoidHom_apply,gridDown_mk] using hχ
  · exact lt_of_not_ge fun hh => hξ (mem_filter.mpr ⟨mem_univ _, r, hr, hh⟩)

end ConeSelection
end
end Seven
end

-- RealLift
section
open Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

variable {m T h d n N l k : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def slideSource (n : ℕ) (j : Fin 6) : Γ n → ℂ := fun y => (q.F n j y : ℂ)

def slideCenters (d l k : ℕ) := slideCell h (d + k*l) q.n

def slideFamily (hl : principalGrid N ≤ principalGrid n) (d : ℕ) (j : Fin 6)
    (b : O × CubeDraw l k) : Γ N → ℂ :=
  if b.1 + cubeSum b.2 ∈ slideCell h d q.n then
    slide (gridDown hl) (slideBox N d) (q.slideSource n j) (gridMap n (b.1 + cubeSum b.2))
  else 0

variable (hl : principalGrid N ≤ principalGrid n)

lemma slideFamily_support (d : ℕ) (j : Fin 6) (b : O × CubeDraw l k)
    (v : Γ N) (hv : v ∉ slideBox N d) : q.slideFamily hl d j b v = 0 := by
  unfold slideFamily
  split <;> simp [slide,hv]

lemma slideFamily_hits (hn : h + 2*d < n) (j : Fin 6) (b : O × CubeDraw l k)
    (v : Γ N) (hv : q.slideFamily hl d j b v ≠ 0) :
    ∃ t ∈ cubeBase d, gridMap N t = v ∧
      b.1 + cubeSum b.2 + t ∈ q.hits j := by
  have he : v ∈ slideBox N d := by
    by_contra h₀
    exact hv (q.slideFamily_support hl _ _ _ _ h₀)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  refine ⟨t,ht,rfl,?_⟩
  suffices h : q.P j (b.1 + cubeSum b.2 + t) ≠ 0 by
    exact mem_filter.mpr ⟨by_contra fun he => h (q.P_support _ _ he),h⟩
  unfold slideFamily at hv
  split at hv
  · rename_i hx
    rw [slide,ite_eq_left he,gridDown_mk,← map_add,slideSource,F] at hv
    rw [lift_at _ _ _ (q.P_support j) _ ?_] at hv
    · exact fun hz => hv (by rw [hz,Complex.ofReal_zero])
    intro a ha hₐ
    have hh := slideCell_inj q.n hn (slideCell_base ha ht) hx
    rw [map_sub,hₐ,map_add,add_sub_cancel_right] at hh
    exact sub_eq_iff_eq_add.mp (hh rfl)
  · exact (hv rfl).elim

lemma slide_outside (d : ℕ) (j : Fin 6) (y : Γ n)
    (hy : y ∉ (slideCell h d q.n).image (gridMap n)) :
    slide (gridDown hl) (slideBox N d) (q.slideSource n j) y = 0 := by
  funext v
  unfold slide
  split
  · rename_i hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    rw [gridDown_mk,slideSource,F,liftWeights]
    change _ = (0:ℂ)
    rw [sum_eq_zero,Complex.ofReal_zero]
    intro a ha
    refine ite_eq_right fun he => hy (mem_image.mpr ⟨a-t,slideCell_base ha ht,?_⟩)
    rw [map_sub,he,add_sub_cancel_right]
  · rfl

variable [Fintype (Γ n)]

theorem slideFamily_sum (hn : h + 2*d < n) (j : Fin 6) (r : CubeDraw l k)
    (g : (Γ N → ℂ) → ℝ) (hg : g 0 = 0) :
    (∑ x ∈ q.slideCenters d l k, g (q.slideFamily hl d j (x,r))) =
    ∑ y, g (slide (gridDown hl) (slideBox N d) (q.slideSource n j) y) := by
  let R := slideCell h d q.n
  let U := (q.slideCenters d l k).filter fun x => x + cubeSum r ∈ R
  have out (x : O) (h₀ : x ∈ q.slideCenters d l k) (hx : x ∉ U) :
      g (q.slideFamily hl d j (x,r)) = 0 := by
    have hn' : x + cubeSum r ∉ slideCell h d q.n := fun he => hx (mem_filter.mpr ⟨h₀,he⟩)
    simp only [slideFamily,ite_eq_right hn',hg]
  rw [← sum_subset (filter_subset _ _) out]
  rw [← sum_subset (subset_univ (R.image (gridMap n)))
    (fun y _ hy => by rw [q.slide_outside hl d j y hy,hg])]
  refine sum_bij (fun x _ => gridMap n (x + cubeSum r)) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_image.mpr ⟨_,(mem_filter.mp hx).2,rfl⟩
  · intro x hx y hy he
    exact add_right_cancel (slideCell_inj q.n hn (mem_filter.mp hx).2 (mem_filter.mp hy).2 he)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h₀ : ht (cubeSum r) ≤ ((k*l:ℕ):ℝ) := by rw [Nat.cast_mul]; exact cubeSum_bound r
    refine ⟨x-cubeSum r,mem_filter.mpr ⟨slideCell_sub hx h₀,?_⟩,?_⟩ <;> rw [sub_add_cancel]
    exact hx
  · intro x hx
    rw [slideFamily,ite_eq_left (mem_filter.mp hx).2]

def slidePrice (h d l k : ℕ) : ℝ := ((h + 2*(d + k*l):ℕ):ℝ)^6

def slidePay (h d l k : ℕ) (_ : O) := (slidePrice h d l k)⁻¹

lemma slidePrice_pos (h d k : ℕ) (l : ℕ) (hd : 0 < d) : 0 < slidePrice h d l k := by
  unfold slidePrice
  positivity

lemma slidePay_nonneg (h d l k : ℕ) (x : O) : 0 ≤ slidePay h d l k x := by
  unfold slidePay slidePrice
  positivity

lemma slidePay_sum (l k : ℕ) (hd : 0 < d) :
    ∑ x ∈ q.slideCenters d l k, slidePay h d l k x = 1 := by
  unfold slidePay
  rw [slideCenters,sum_const,slideCell_card,nsmul_eq_mul,Nat.cast_pow]
  exact mul_inv_cancel₀ (slidePrice_pos h d k l hd).ne'

theorem slideFamily_mean (hn : h + 2*d < n) (hl' : 0 < l) (k : ℕ) (j : Fin 6)
    (g : (Γ N → ℂ) → ℝ) (hg : g 0 = 0) :
    (∑ x ∈ q.slideCenters d l k ×ˢ (univ : Finset (CubeDraw l k)),
      cubeWeight (slidePay h d l k) x * g (q.slideFamily hl d j x)) =
    (slidePrice h d l k)⁻¹ *
      ∑ y, g (slide (gridDown hl) (slideBox N d) (q.slideSource n j) y) := by
  have : Nonempty (CubeSample l) := cubeSample_nonempty hl'
  rw [cubeWeight_sum]
  simp only [slidePay,← mul_sum,← expect_sum_comm,q.slideFamily_sum hl hn j _ g hg,
    Fintype.expect_const]

omit [Fintype (Γ n)] in
lemma slideFamily_size (hn : h + 2*d < n) (j : Fin 6) (b : O × CubeDraw l k) :
    ∑ v ∈ slideBox N d, ‖q.slideFamily hl d j b v‖^2 ≤ ((slideBox N d).card : ℝ) := by
  have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
    intro x hx y hy he
    apply gridMap_eq_of_ht _ he
    exact (coneCell_ht hx hy).trans_lt (by exact_mod_cast (show h < n by omega))
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun v hv => ?_).trans_eq (by simp)
  unfold slideFamily
  split
  · rw [slide,ite_eq_left hv,slideSource]
    rcases q.F_indicator hi j (gridMap n (b.1 + cubeSum b.2) + gridDown hl v) with he|he <;>
      rw [he] <;> simp
  · simp

lemma slideSource_mass (hn : h < n) (j : Fin 6) :
    ∑ y, ‖q.slideSource n j y‖^2 ≤ totalMass (q.F n) := by
  have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
    intro x hx y hy he
    exact gridMap_eq_of_ht ((coneCell_ht hx hy).trans_lt (by exact_mod_cast hn)) he
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ y, q.F n i y)
    (fun i _ => sum_nonneg fun y _ => ?_) (mem_univ j))
  · refine sum_le_sum fun y _ => ?_
    rcases q.F_indicator hi j y with he|he <;> simp [slideSource,he]
  · rcases q.F_indicator hi i y with he|he <;> simp [he]

def slideMap {P : Type*} (J : P → Ideal O) (hj : ∀ p, principalGrid N ≤ J p)
    (p : P) : Γ N →+ (O ⧸ J p) := (Ideal.Quotient.factor (hj p)).toAddMonoidHom

end ConeSelection
end
end Seven
end

-- RealAvoid
section
open Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

variable {P : Type*} {m T h d n N l k : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    (hl : principalGrid N ≤ principalGrid n)
    (J : P → Ideal O) (hj : ∀ p, principalGrid N ≤ J p)

def slideForbidden (j : Fin 6) (b : O × CubeDraw l k) (p : P) : O ⧸ J p :=
  -Ideal.Quotient.mk (J p) (b.1 + cubeSum b.2 + shiftedPosition z q.b₀ j)

lemma slideAvoid (hn : h + 2*d < n) (hc : 0 ≤ c)
    (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*T))^6)
    (j : Fin 6) (b : O × CubeDraw l k) (p : P) (v : Γ N)
    (he : slideMap J hj p v = q.slideForbidden J j b p) : q.slideFamily hl d j b v = 0 := by
  by_contra h₀
  obtain ⟨t,_,rfl,hx⟩ := q.slideFamily_hits hl hn j b v h₀
  let y := b.1 + cubeSum b.2 + t + shiftedPosition z q.b₀ j
  have hp : Prime y := q.hits_prime _ _ hx
  have hh := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ)))
    (fun w => ((q.hits_balanced _ _ hx).2 w).1)
  rw [deg_eq,cone_degree] at hh
  have hlt : ((J p).absNorm:ℝ) < nrm y := (hJ p).2.trans_le hh
  have hmax : (spanI y).IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have hmem : y ∈ J p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk (J p) t =
      -Ideal.Quotient.mk (J p) (b.1 + cubeSum b.2 + shiftedPosition z q.b₀ j) at he
    rw [show y = t + (b.1 + cubeSum b.2 + shiftedPosition z q.b₀ j) by unfold y; ring,
      map_add,he,neg_add_cancel]
  have hle : spanI y ≤ J p := by
    rw [spanI,Ideal.span_singleton_le_iff_mem]
    exact hmem
  rw [← hmax.eq_of_le (hJ p).1 hle,absNorm_spanI] at hlt
  exact (lt_irrefl _ hlt)

def slidePerm (j : Fin 6) (x : O) (p : P) : (O ⧸ J p) ≃ (O ⧸ J p) :=
  (Equiv.addLeft (Ideal.Quotient.mk (J p) (x + shiftedPosition z q.b₀ j))).trans
    (Equiv.neg _)

variable [∀ p, Fintype (O ⧸ J p)]

theorem slide_CRT (hc : Pairwise (Function.onFun IsCoprime J))
    {B H : ℕ} (hd : 0 < d) (hl' : 0 < l) (hb : geoConst K * H ≤ B) (I : Finset P)
    (hq : (∏ p ∈ I, Fintype.card (O ⧸ J p)) < H^6)
    {η : ℝ} (hη : (24*B / (l:ℝ))^k * (H:ℝ)^6 ≤ η) (j : Fin 6) :
    CRTApprox (q.slideCenters d l k ×ˢ (univ : Finset (CubeDraw l k)))
      (cubeWeight (slidePay h d l k)) (fun p => O ⧸ J p) (q.slideForbidden J j) I η := by
  refine cube_CRTApprox (fun p => O ⧸ J p) I (fun p : I => J p)
    (fun i j hij => hc (Subtype.coe_injective.ne hij)) hl' hb hq hη _ _
    (fun x _ => slidePay_nonneg _ _ _ _ x) (q.slidePay_sum l k hd) _
    (fun x p => q.slidePerm J j x p) ?_
  intro x _ r p
  change -Ideal.Quotient.mk (J p) (x + cubeSum r + shiftedPosition z q.b₀ j) =
    -(Ideal.Quotient.mk (J p) (x + shiftedPosition z q.b₀ j) + Ideal.Quotient.mk (J p) (cubeSum r))
  rw [add_right_comm x, map_add]

end ConeSelection
end
end Seven
end

-- RealBound
section
open Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

lemma slide_numeric {r D L Z Δ I M V Y : ℝ} (hr : 0 ≤ r) (hD : 0 < D) (hL : 0 < L)
    (hΔ : 0 ≤ Δ) (hI : I ≤ 2) (hM : 20*r*D*(r+1)*Δ*L ≤ M)
    (hV : D/2 * V ≤ Y)
    (hY : r * (L⁻¹ * Y) ≤ L⁻¹ * (D * Z) + 10*r*D*D*(r+1)*Δ*I)
    (hZ : Z ≤ M) : r * V ≤ 4 * M := by
  have h₁ := mul_le_mul_of_nonneg_left hY hL.le
  have h₂ : 10*r*D*D*(r+1)*Δ*I*L ≤ D * M := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI
      (by positivity : 0 ≤ 10*r*D*D*(r+1)*Δ)) hL.le).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hM hD.le)
  have h₃ : r * Y ≤ D * Z + 10*r*D*D*(r+1)*Δ*I*L := by
    rw [mul_add,mul_left_comm L r,mul_inv_cancel_left₀ hL.ne',
      mul_inv_cancel_left₀ hL.ne',mul_comm L] at h₁
    exact h₁
  apply le_of_mul_le_mul_left _ hD
  linarith only [h₃,h₂,mul_le_mul_of_nonneg_left hZ hD.le,mul_le_mul_of_nonneg_left hV hr]

variable {P : Type*} [Fintype P] {m T h d n N l k H B : ℕ}
    {z : O} {ε δ c C : ℝ} {S : Finset ℕ} (q : ConeSelection m z ε δ c C T h S)
    [Fintype (Γ n)] [Fintype (Γ N)]
    (hl : principalGrid N ≤ principalGrid n)
    (J : P → Ideal O) (hj : ∀ p, principalGrid N ≤ J p) [∀ p, Fintype (O ⧸ J p)]

set_option maxHeartbeats 800000 in
theorem slide_final (hn : h + 2*d < n) (hd : d < N) (hc : 0 ≤ c)
    (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*T))^6)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    (hd' : 0 < d) (hl' : 0 < l) (hb : geoConst K * H ≤ B)
    {𝒲 : Finset (Finset P)} (hq : ∀ I ∈ 𝒲, ∀ I' ∈ 𝒲,
      (∏ p ∈ I ∪ I', Fintype.card (O ⧸ J p)) < H^6)
    {η : ℝ} (hη : 0 ≤ η) (hη' : (24*B / (l:ℝ))^k * (H:ℝ)^6 ≤ η)
    (hlabels : ((realLabels (fun p => O ⧸ J p) 𝒲).card : ℝ) * η ≤ 1)
    {r Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (hM : 20*r*(d:ℝ)^6*(r+1)*Δ*slidePrice h d l k ≤ totalMass (q.F n))
    (a : AddChar (Γ N) ℂ → ℝ) (y : ℝ) (φ : P → AddChar (Γ N) ℂ → ℝ)
    (ha : ∀ ξ, -r ≤ a ξ) (hy : 0 ≤ y) (hφ : FibreConstant (fun p => O ⧸ J p) (slideMap J hj) φ)
    (hcert : ∀ t ∈ Set.Icc (-r) 0, ∃ U, RowCertificate (fun p => O ⧸ J p)
      (slideMap J hj) 𝒲 (fun ξ => a ξ - t) y φ (Δ^2) U)
    (j : Fin 6) (E : Finset (AddChar (Γ N) ℂ)) (E' : Finset (AddChar (Γ n) ℂ))
    (hcut : ∀ ξ, a ξ ≤ 1 - if ξ ∈ E then r else 0)
    (hkeep : ((slideBox N d).card : ℝ) / 2 * fiberWeight (q.slideSource n j) E' ≤
      ∑ x, fiberWeight (slide (gridDown hl) (slideBox N d) (q.slideSource n j) x) E) :
    r * fiberWeight (q.slideSource n j) E' ≤ 4 * totalMass (q.F n) := by
  let R := q.slideCenters d l k ×ˢ (univ : Finset (CubeDraw l k))
  let w : O × CubeDraw l k → ℝ := cubeWeight (slidePay h d l k)
  have hw : ∀ b ∈ R, 0 ≤ w b := fun b _ =>
    div_nonneg (slidePay_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have h₀ : (∑ x ∈ R, w x) = 1 := (cubeWeight_total _ _ hl' k).trans (q.slidePay_sum l k hd')
  have h₁ := fiberWeight_mask_upper (fun p => O ⧸ J p) (slideMap J hj) a y φ R w
    (q.slideForbidden J j) hw hr (Nat.cast_nonneg (slideBox N d).card) hη hΔ hΔ'
    (fun I hi I' hi' => q.slide_CRT J hcop hd' hl' hb _ (hq I hi I' hi') hη' j)
    ha hy hφ hcert (slideBox N d) (q.slideFamily hl d j)
    (fun b _ => q.slideFamily_support hl _ _ b) (fun b _ => q.slideFamily_size hl hn j b)
    (fun b _ => q.slideAvoid hl J hj hn hc hJ j b) E hcut
  have hI : realInflation (fun p => O ⧸ J p) R w 𝒲 η ≤ 2 := by
    rw [realInflation,h₀]
    linarith only [hlabels]
  have ht := q.slideFamily_mean hl hn hl' k j
  have he := ht (fun f => fiberWeight f E) (by simp [fiberWeight,fiberFourier])
  have hm := ht (fun f => ∑ v, ‖f v‖^2) (by simp)
  rw [slide_mass] at hm
  unfold R w at h₁
  rw [he,hm] at h₁
  refine slide_numeric hr ?_ (slidePrice_pos _ _ _ _ hd') hΔ.le hI ?_ hkeep h₁
    (q.slideSource_mass (by omega) j)
  · rw [slideBox_card hd]
    positivity
  · rw [slideBox_card hd,Nat.cast_pow]
    exact hM

end ConeSelection
end
end Seven
end

