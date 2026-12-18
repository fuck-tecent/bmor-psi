import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof005
import Mathlib.Algebra.Polynomial.FieldDivision
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseClosure
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof006
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof007
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof002
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof004

/- UnbalOrder05 -/
namespace Chowla05.Unbal
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n L b : ℕ} {D R M S P Q f : R3}

def primeIn (P D : R3) : Prop := P.Monic ∧ Irreducible P ∧ P ∣ D

def factors (D : R3) := (monicDivisors05 D).filter Irreducible

theorem mem_factors (hm : D.Monic) : P ∈ factors D ↔ primeIn P D := by
  rw [factors,mem_filter,mem_monicDivisors05 hm.ne_zero,primeIn]
  tauto

theorem primeIn.mono (hp : primeIn P D) (hd : D ∣ R) : primeIn P R :=
  ⟨hp.1,hp.2.1,hp.2.2.trans hd⟩

theorem prime_mul : primeIn P (D*R) ↔ primeIn P D ∨ primeIn P R := by
  constructor
  · rintro ⟨hm,hi,hd⟩
    exact (hi.prime.dvd_or_dvd hd).imp (fun h => ⟨hm,hi,h⟩) (fun h => ⟨hm,hi,h⟩)
  · exact fun h => h.elim (fun hp => hp.mono (dvd_mul_right _ _))
      (fun hp => hp.mono (dvd_mul_left _ _))

theorem prime_dvd {P Q : R3} (hp : Irreducible P) (hq : primeIn Q P) (hm : P.Monic) :
    Q = P := eq_of_monic_of_associated hq.1 hm (hq.2.1.associated_of_dvd hp hq.2.2)

def index (n : ℕ) : (basisBox (n+1)) ≃ Fin (3^(n+1)) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,basisBox_card])

def code (n : ℕ) (P : R3) : ℕ :=
  if h : P ∈ basisBox (n+1) then (index n ⟨P,h⟩).val else 0

theorem code_lt (n : ℕ) (P : R3) : code n P < 3^(n+1) := by
  unfold code
  split
  · exact Fin.isLt _
  · positivity

theorem code_inj (hf : f.Monic) (hn : f.natDegree ≤ n)
    (hp : primeIn P f) (hq : primeIn Q f) (he : code n P = code n Q) : P = Q := by
  have ht (U) (hu : primeIn U f) : U ∈ basisBox (n+1) :=
    (basisBox_mem _ _).mpr ((natDegree_lt_iff_degree_lt hu.1.ne_zero).mp
      (Nat.lt_succ_of_le ((natDegree_le_of_dvd hu.2.2 hf.ne_zero).trans hn)))
  rw [code,code,dite_eq_left (ht _ hp),dite_eq_left (ht _ hq)] at he
  exact congrArg Subtype.val ((index n).injective (Fin.ext he))

def Before (n : ℕ) (D R : R3) : Prop :=
  ∀ P, primeIn P D → ∀ Q, primeIn Q R → code n P ≤ code n Q

def Smooth (b : ℕ) (D : R3) : Prop := ∀ P, primeIn P D → P.natDegree ≤ b

theorem smooth_mul : Smooth b (D*R) ↔ Smooth b D ∧ Smooth b R := by
  constructor
  · intro h
    exact ⟨fun P hp => h P (prime_mul.mpr (.inl hp)),fun P hp => h P (prime_mul.mpr (.inr hp))⟩
  · rintro ⟨h,h'⟩ P hp
    exact (prime_mul.mp hp).elim (h P) (h' P)

def Stop (n L : ℕ) (D : R3) : Prop :=
  L ≤ D.natDegree ∧ ∃ P, primeIn P D ∧ D.natDegree < L+P.natDegree ∧
    ∀ Q, primeIn Q D → code n Q ≤ code n P

/-- Grow a leading product of prime factors, taking the minimum remaining rank
    at each step. The monic quotient records all remaining multiplicities. -/
theorem grow {D R : R3} (n : ℕ) (hD : D.Monic) (hR : R.Monic) (h : Before n D R)
    (hs : D.natDegree < L) (hl : L ≤ (D*R).natDegree) :
    ∃ M S, M.Monic ∧ S.Monic ∧ D*R = M*S ∧ Stop n L M ∧ Before n M S := by
  have hr : 0 < R.natDegree := by rw [hD.natDegree_mul hR] at hl; omega
  have ht : (factors R).Nonempty := by
    obtain ⟨P,hp⟩ := exists_monic_irreducible_factor R (not_isUnit_of_natDegree_pos R hr)
    exact ⟨P,(mem_factors hR).mpr hp⟩
  obtain ⟨P,hp,hmin⟩ := exists_min_image (factors R) (code n) ht
  obtain ⟨hm,hi,S,he⟩ := (mem_factors hR).mp hp
  have hS := hm.of_mul_monic_left (he ▸ hR)
  have hd : S ∣ R := by rw [he]; exact dvd_mul_left _ _
  have hh : Before n (D*P) S := by
    intro Q hQ T hT
    rcases prime_mul.mp hQ with hQ|hQ
    · exact h Q hQ T (hT.mono hd)
    · rw [prime_dvd hi hQ hm]
      exact hmin _ ((mem_factors hR).mpr (hT.mono hd))
  rw [he,← mul_assoc] at hl ⊢
  by_cases hstop : L ≤ (D*P).natDegree
  · refine ⟨D*P,S,hD.mul hm,hS,rfl,⟨hstop,P,⟨hm,hi,dvd_mul_left _ _⟩,?_,?_⟩,hh⟩
    · rw [hD.natDegree_mul hm]; omega
    · intro Q hQ
      rcases prime_mul.mp hQ with hQ|hQ
      · exact h Q hQ P ((mem_factors hR).mp hp)
      · rw [prime_dvd hi hQ hm]
  · exact grow n (hD.mul hm) hS hh (by omega) hl
termination_by R.natDegree
decreasing_by
  rw [he,hm.natDegree_mul hS]
  have := hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  omega

theorem initial_product_exists (n : ℕ) (hf : f.Monic) (hL : 0 < L) (hl : L ≤ f.natDegree) :
    ∃ D R, D.Monic ∧ R.Monic ∧ f = D*R ∧ Stop n L D ∧ Before n D R := by
  have h : Before n 1 f := by
    intro P hp
    exact (hp.2.1.not_isUnit (isUnit_of_dvd_one hp.2.2)).elim
  simpa only [one_mul] using grow n monic_one hf h (by simpa using hL) (by simpa using hl)

/-- Initial segments of the same ordered multiset are comparable. -/
theorem comparable (hd : D.Monic) (hr : R.Monic) (he : D*R=M*S)
    (hn : (D*R).natDegree ≤ n) (h : Before n D R) (h' : Before n M S) :
    D ∣ M ∨ M ∣ D := by
  let G := EuclideanDomain.gcd D M
  have hg : G ≠ 0 := ne_zero_of_dvd_ne_zero hd.ne_zero (EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨U,hu⟩ : G ∣ D := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨V,hv⟩ : G ∣ M := EuclideanDomain.gcd_dvd_right _ _
  have hcop : IsCoprime U V := by
    let a := EuclideanDomain.gcdA D M
    let b := EuclideanDomain.gcdB D M
    have hb : G = D*a+M*b := EuclideanDomain.gcd_eq_gcd_ab D M
    refine ⟨a,b,mul_left_cancel₀ hg ?_⟩
    calc
      G*(a*U+b*V) = G*U*a+G*V*b := by ring
      _ = G*1 := by rw [← hu,← hv,← hb,mul_one]
  have he' : U*R=V*S := by
    apply mul_left_cancel₀ hg
    rw [←mul_assoc,←mul_assoc,←hu,←hv,he]
  by_contra! hno
  have hU : ¬ IsUnit U := fun hunit => hno.1 (by rw [hu,hv]; exact mul_dvd_mul_left _ (hunit.dvd))
  have hV : ¬ IsUnit V := fun hunit => hno.2 (by rw [hu,hv]; exact mul_dvd_mul_left _ (hunit.dvd))
  obtain ⟨P,hp⟩ := exists_monic_irreducible_factor U hU
  obtain ⟨Q,hq⟩ := exists_monic_irreducible_factor V hV
  have hp' : primeIn P U := hp
  have hq' : primeIn Q V := hq
  have hpD := hp'.mono (show U ∣ D by rw [hu]; exact dvd_mul_left _ _)
  have hqM := hq'.mono (show V ∣ M by rw [hv]; exact dvd_mul_left _ _)
  have hpS := hp'.mono (hcop.dvd_of_dvd_mul_left (show U ∣ V*S by rw [← he']; exact dvd_mul_right _ _))
  have hqR := hq'.mono (hcop.symm.dvd_of_dvd_mul_left (show V ∣ U*R by rw [he']; exact dvd_mul_right _ _))
  have heq := code_inj (hd.mul hr) hn (prime_mul.mpr (.inl hpD)) (prime_mul.mpr (.inr hqR))
    (le_antisymm (h _ hpD _ hqR) (h' _ hqM _ hpS))
  exact hp'.2.1.not_isUnit (hcop.isUnit_of_dvd' hp'.2.2 (heq.symm ▸ hq'.2.2))

theorem initial_product_eq_of_dvd (hd : D.Monic) (hr : R.Monic) (hm : M.Monic) (he : D*R=M*S)
    (hn : (D*R).natDegree ≤ n) (hs : Stop n L D) (hs' : Stop n L M)
    (h : Before n D R) (hdm : D ∣ M) : D = M := by
  obtain ⟨T,ht⟩ := hdm
  have ht' := hd.of_mul_monic_left (ht ▸ hm)
  have hr' : R = T*S := mul_left_cancel₀ hd.ne_zero (by rw [← mul_assoc,← ht,he])
  by_cases hz : T.natDegree = 0
  · rw [ht,eq_one_of_monic_natDegree_zero ht' hz,mul_one]
  obtain ⟨Q,hq⟩ := exists_monic_irreducible_factor T (not_isUnit_of_natDegree_pos T (by omega))
  have hq' : primeIn Q T := hq
  obtain ⟨_,P,hp,hsmall,hmax⟩ := hs'
  have hpT : P ∣ T := by
    have hp' := hp
    rw [ht] at hp'
    rcases prime_mul.mp hp' with hpD|hpT
    · have hqR := hq'.mono (show T ∣ R by rw [hr']; exact dvd_mul_right _ _)
      have hqM := hq'.mono (show T ∣ M by rw [ht]; exact dvd_mul_left _ _)
      have heq := code_inj (hd.mul hr) hn (prime_mul.mpr (.inl hpD)) (prime_mul.mpr (.inr hqR))
        (le_antisymm (h _ hpD _ hqR) (hmax Q hqM))
      exact heq.symm ▸ hq'.2.2
    · exact hpT.2.2
  have hle := natDegree_le_of_dvd hpT ht'.ne_zero
  rw [ht,hd.natDegree_mul ht'] at hsmall
  have := hs.1
  omega

theorem initial_product_unique (hd : D.Monic) (hr : R.Monic) (hm : M.Monic) (hs : S.Monic)
    (he : D*R=M*S) (hn : (D*R).natDegree ≤ n)
    (h₁ : Stop n L D) (h₂ : Stop n L M) (h : Before n D R) (h' : Before n M S) :
    D = M ∧ R = S := by
  have hdm : D=M := (comparable hd hr he hn h h').elim
    (initial_product_eq_of_dvd hd hr hm he hn h₁ h₂ h)
    (fun hmd => (initial_product_eq_of_dvd hm hs hd he.symm (he ▸ hn) h₂ h₁ h' hmd).symm)
  exact ⟨hdm,mul_left_cancel₀ hd.ne_zero (he.trans (by rw [hdm]))⟩

end
end Chowla05.Unbal



namespace Chowla05.Unbal
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d L b : ℕ} {D R M S P Q f : R3}

def big (b : ℕ) (D : R3) : Prop := b < D.natDegree ∧ Irreducible D
def small (n L b : ℕ) (D : R3) : Prop := Stop n L D ∧ Smooth b D

def accept (n L b : ℕ) (D R : R3) : Prop :=
  big b D ∨ small n L b D ∧ Smooth b R ∧ Before n D R

def last (n : ℕ) (D : R3) : ℕ := (factors D).sup (code n)
def first (n : ℕ) (R : R3) : ℕ :=
  (insert (3^(n+1)) ((factors R).image (code n))).min' (insert_nonempty _ _)

theorem last_le (n : ℕ) (D : R3) : last n D ≤ 3^(n+1) :=
  Finset.sup_le fun P _ => (code_lt n P).le

theorem first_le (n : ℕ) (R : R3) : first n R ≤ 3^(n+1) :=
  min'_le _ _ (mem_insert_self _ _)

theorem before_iff (n : ℕ) (hd : D.Monic) (hr : R.Monic) :
    Before n D R ↔ last n D ≤ first n R := by
  constructor
  · intro h
    apply le_min'
    intro i hi
    rcases mem_insert.mp hi with rfl|hQ
    · exact last_le n D
    obtain ⟨Q,hQmem,rfl⟩ := mem_image.mp hQ
    exact Finset.sup_le fun P hp => h P ((mem_factors hd).mp hp) Q ((mem_factors hr).mp hQmem)
  · intro h P hp Q hq
    have hl : code n P ≤ last n D := le_sup (f := code n) ((mem_factors hd).mpr hp)
    have hh : first n R ≤ code n Q :=
      min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ ((mem_factors hr).mpr hq)))
    exact hl.trans (h.trans hh)

theorem rank_lt (n : ℕ) : 3^(n+1) < 2^(2*(n+1)) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 3 < 2^2) (by omega)

theorem small_degree (h : small n L b D) : L ≤ D.natDegree ∧ D.natDegree < L+b := by
  obtain ⟨⟨hl,P,hp,h₁,_⟩,hs⟩ := h
  exact ⟨hl,h₁.trans_le (Nat.add_le_add_left (hs P hp) L)⟩

theorem big_not_smooth (hd : D.Monic) (h : big b D) : ¬ Smooth b D :=
  fun hs => h.1.not_ge (hs D ⟨hd,h.2,dvd_refl _⟩)

theorem big_unique (hd : D.Monic) (hm : M.Monic) (hf : f.Monic)
    (hn : f.natDegree ≤ 2*b) (h : big b D) (h' : big b M) (hD : D ∣ f) (hM : M ∣ f) :
    D = M := by
  by_contra he
  have hc : IsCoprime D M := h.2.coprime_iff_not_dvd.mpr
    (fun h₀ => he (eq_of_monic_of_associated hd hm (h.2.associated_of_dvd h'.2 h₀)))
  have ht := natDegree_le_of_dvd (hc.mul_dvd hD hM) hf.ne_zero
  rw [hd.natDegree_mul hm] at ht
  have := h.1
  have := h'.1
  omega

theorem choose_split (n : ℕ) (hf : f.Monic) (hL : 0 < L) (hl : L ≤ f.natDegree) (b : ℕ) :
    ∃ D ∈ monicDivisors05 f, accept n L b D (f /ₘ D) := by
  by_cases h : Smooth b f
  · obtain ⟨D,R,hd,hr,rfl,hs,hb⟩ := initial_product_exists n hf hL hl
    obtain ⟨h₁,h₂⟩ := smooth_mul.mp h
    refine ⟨D,(mem_monicDivisors05 hf.ne_zero).mpr ⟨hd,dvd_mul_right _ _⟩,Or.inr ?_⟩
    rw [mul_divByMonic_cancel_left _ hd]
    exact ⟨⟨hs,h₁⟩,h₂,hb⟩
  · unfold Smooth at h
    push Not at h
    obtain ⟨P,⟨hm,hi,hp⟩,hh⟩ := h
    exact ⟨P,(mem_monicDivisors05 hf.ne_zero).mpr ⟨hm,hp⟩,Or.inl ⟨hh,hi⟩⟩

theorem unique_split (hf : f.Monic) (hn : f.natDegree ≤ n) (hb : f.natDegree ≤ 2*b)
    (hd : D ∈ monicDivisors05 f) (hm : M ∈ monicDivisors05 f)
    (h : accept n L b D (f /ₘ D)) (h' : accept n L b M (f /ₘ M)) : D = M := by
  obtain ⟨hd,hD⟩ := (mem_monicDivisors05 hf.ne_zero).mp hd
  obtain ⟨hm,hM⟩ := (mem_monicDivisors05 hf.ne_zero).mp hm
  have hd' : D*(f /ₘ D)=f := by obtain ⟨R,he⟩ := hD; rw [he,mul_divByMonic_cancel_left _ hd]
  have hm' : M*(f /ₘ M)=f := by obtain ⟨S,he⟩ := hM; rw [he,mul_divByMonic_cancel_left _ hm]
  rcases h with h|⟨⟨hs,h₁⟩,h₂,h₃⟩ <;> rcases h' with h'|⟨⟨ht,h₄⟩,h₅,h₆⟩
  · exact big_unique hd hm hf hb h h' hD hM
  · have hu := smooth_mul.mpr ⟨h₄,h₅⟩
    rw [hm'] at hu
    exact (h.1.not_ge (hu D ⟨hd,h.2,hD⟩)).elim
  · have hu := smooth_mul.mpr ⟨h₁,h₂⟩
    rw [hd'] at hu
    exact (h'.1.not_ge (hu M ⟨hm,h'.2,hM⟩)).elim
  · exact (initial_product_unique hd (hd.of_mul_monic_left (hd'.symm ▸ hf))
      hm (hm.of_mul_monic_left (hm'.symm ▸ hf)) (hd'.trans hm'.symm)
      (hd'.symm ▸ hn) hs ht h₃ h₆).1

/-- Exact decomposition of an arbitrary function of the larger divisor.
    All weights of the quotient, including coprimality masks, remain intact. -/
theorem decompose (hd : d ≤ n) (hb : d ≤ 2*b) (hL : 0 < L) (hl : L ≤ d)
    (w : R3 → ℂ) :
    (∑ f ∈ countMonicBox d, w f) =
    ∑ x ∈ range (d+1), ∑ D ∈ countMonicBox x, ∑ R ∈ countMonicBox (d-x),
      if accept n L b D R then w (D*R) else 0 := by
  rw [← split_sum_full d (fun D R => if accept n L b D R then w (D*R) else 0)]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨hm,he⟩ := (countMonicBox_mem _ _).mp hf
  obtain ⟨D,hD,ha⟩ := choose_split n hm hL (hl.trans_eq he.symm) b
  rw [sum_eq_single_of_mem D hD,ite_eq_left ha]
  · obtain ⟨hp,R,rfl⟩ := (mem_monicDivisors05 hm.ne_zero).mp hD
    rw [mul_divByMonic_cancel_left _ hp]
  · intro M hM hne
    exact ite_eq_right (fun h => hne
      (unique_split hm (he.trans_le hd) (he.trans_le hb) hM hD h ha))

end
end Chowla05.Unbal

/- UnbalBits05 -/
namespace Chowla05.Unbal
open Finset
open scoped Classical
noncomputable section

variable {B i j : ℕ}

abbrev Signs (B : ℕ) := Fin (2^B) → Bool

def sign (s : Signs B) (i : Fin (2^B)) : ℂ := if s i then 1 else -1

theorem sign_norm (s : Signs B) (i : Fin (2^B)) : ‖sign s i‖ = 1 := by
  unfold sign
  split <;> simp

def flip (i : Fin (2^B)) (s : Signs B) : Signs B := fun j =>
  if j=i then !(s j) else s j

theorem flip_invol (i : Fin (2^B)) : Function.Involutive (flip i) := by
  intro s
  funext j
  by_cases h : j=i <;> simp [flip,h]

/-- Uniform independent signs realize exact equality. -/
theorem sign_orth (i j : Fin (2^B)) :
    (∑ s : Signs B, sign s i*sign s j) =
      if i=j then (Fintype.card (Signs B):ℂ) else 0 := by
  by_cases h : i=j
  · subst j
    have hs (s : Signs B) : sign s i*sign s i = 1 := by unfold sign; split <;> norm_num
    simp [hs]
  rw [ite_eq_right h]
  have hf (s : Signs B) : sign (flip i s) i*sign (flip i s) j = -(sign s i*sign s j) := by
    have hi : sign (flip i s) i = -sign s i := by cases he : s i <;> simp [sign,flip,he]
    have hj : sign (flip i s) j = sign s j := by simp [sign,flip,Ne.symm h]
    rw [hi,hj,neg_mul]
  let e : Signs B ≃ Signs B := (flip_invol i).toPerm
  have he : (∑ s : Signs B, sign (flip i s) i*sign (flip i s) j) =
      ∑ s : Signs B, sign s i*sign s j := Equiv.sum_comp e (fun s => sign s i*sign s j)
  simp_rw [hf,sum_neg_distrib] at he
  exact (neg_eq_self.mp he)

def coord (B i : ℕ) : Fin (2^B) := ⟨i % (2^B),Nat.mod_lt _ (by positivity)⟩

theorem coord_eq (hi : i < 2^B) (hj : j < 2^B) :
    coord B i = coord B j ↔ i=j := by
  rw [Fin.ext_iff]
  simp only [coord,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

def bitTerm (k i j : ℕ) : ℂ :=
  if i/2^(k+1) = j/2^(k+1) ∧ Nat.mod (i/2^k) 2=0 ∧ Nat.mod (j/2^k) 2=1 then 1 else 0

theorem bitStep (k i j : ℕ) :
    bitTerm k i j = (if i/2^k < j/2^k then (1:ℂ) else 0) -
      (if i/2^(k+1) < j/2^(k+1) then (1:ℂ) else 0) := by
  have hmod (a : ℕ) : Nat.mod a 2 = a - 2*(a/2) := Nat.mod_eq_sub_mul_div
  simp only [bitTerm,pow_succ,← Nat.div_div_eq_div_mul,hmod]
  split_ifs <;> norm_num <;> omega

theorem bitSum (hi : i < 2^B) (hj : j < 2^B) :
    (if i ≤ j then (1:ℂ) else 0) = (if i=j then (1:ℂ) else 0) +
      ∑ k ∈ range B, bitTerm k i j := by
  simp_rw [bitStep]
  rw [sum_range_sub' (fun k => if i/2^k < j/2^k then (1:ℂ) else 0)]
  simp only [pow_zero,Nat.div_one,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,lt_self_iff_false,
    ite_false,sub_zero]
  split_ifs <;> norm_num <;> omega

variable {α β : Type*} {D : Finset α} {R : Finset β} {w : α → β → ℂ} {K : ℝ}

def Bounded (D : Finset α) (R : Finset β) (w : α → β → ℂ) (K : ℝ) : Prop :=
  ∀ (a : α → ℂ) (b : β → ℂ), (∀ d, ‖a d‖ ≤ 1) → (∀ r, ‖b r‖ ≤ 1) →
    ‖∑ d ∈ D, ∑ r ∈ R, a d*b r*w d r‖ ≤ K

theorem Bounded.equal (h : Bounded D R w K) (i : α → ℕ) (j : β → ℕ)
    (hi : ∀ d ∈ D, i d < 2^B) (hj : ∀ r ∈ R, j r < 2^B)
    (a : α → ℂ) (b : β → ℂ) (ha : ∀ d, ‖a d‖ ≤ 1) (hb : ∀ r, ‖b r‖ ≤ 1) :
    ‖∑ d ∈ D, ∑ r ∈ R, if i d=j r then a d*b r*w d r else 0‖ ≤ K := by
  let f (s : Signs B) (d : α) := a d*sign s (coord B (i d))
  let g (s : Signs B) (r : β) := b r*sign s (coord B (j r))
  have hf (s : Signs B) (d) : ‖f s d‖ ≤ 1 := by simpa only [f,norm_mul,sign_norm,mul_one] using ha d
  have hg (s : Signs B) (r) : ‖g s r‖ ≤ 1 := by simpa only [g,norm_mul,sign_norm,mul_one] using hb r
  have he : (∑ s : Signs B, ∑ d ∈ D, ∑ r ∈ R, f s d*g s r*w d r) =
      (Fintype.card (Signs B):ℂ) * ∑ d ∈ D, ∑ r ∈ R,
        if i d=j r then a d*b r*w d r else 0 := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hs (s : Signs B) : f s d*g s r*w d r =
        sign s (coord B (i d))*sign s (coord B (j r))*(a d*b r*w d r) := by
      unfold f g
      ring
    simp_rw [hs]
    rw [← sum_mul,sign_orth]
    simp only [coord_eq (hi d hd) (hj r hr)]
    split <;> simp
  have hpos : 0 < (Fintype.card (Signs B):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← Complex.norm_natCast,← norm_mul,← he]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s := univ) (fun s _ => h (f s) (g s) (hf s) (hg s))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Complex.norm_natCast]

theorem Bounded.compare (h : Bounded D R w K) (i : α → ℕ) (j : β → ℕ)
    (hi : ∀ d ∈ D, i d < 2^B) (hj : ∀ r ∈ R, j r < 2^B) :
    ‖∑ d ∈ D, ∑ r ∈ R, if i d ≤ j r then w d r else 0‖ ≤ ((B:ℝ)+1)*K := by
  have hz : ‖∑ d ∈ D, ∑ r ∈ R, if i d=j r then w d r else 0‖ ≤ K := by
    simpa only [one_mul] using h.equal i j hi hj (fun _ => 1) (fun _ => 1)
      (fun _ => (norm_one (α := ℂ)).le) (fun _ => (norm_one (α := ℂ)).le)
  have hk (k : ℕ) : ‖∑ d ∈ D, ∑ r ∈ R, bitTerm k (i d) (j r)*w d r‖ ≤ K := by
    have H := h.equal (fun d => i d/2^(k+1)) (fun r => j r/2^(k+1))
      (fun d hd => (Nat.div_le_self _ _).trans_lt (hi d hd))
      (fun r hr => (Nat.div_le_self _ _).trans_lt (hj r hr))
      (fun d => if Nat.mod (i d/2^k) 2=0 then 1 else 0) (fun r => if Nat.mod (j r/2^k) 2=1 then 1 else 0)
      (fun _ => by split <;> simp) (fun _ => by split <;> simp)
    refine le_trans (le_of_eq (congrArg norm ?_)) H
    refine sum_congr rfl fun d _ => sum_congr rfl fun r _ => ?_
    by_cases h₁ : i d/2^(k+1) = j r/2^(k+1) <;>
      by_cases h₂ : Nat.mod (i d/2^k) 2=0 <;> by_cases h₃ : Nat.mod (j r/2^k) 2=1 <;>
      simp [bitTerm,h₁,h₂,h₃]
  have he (d : α) (hd : d ∈ D) (r : β) (hr : r ∈ R) :
      (if i d ≤ j r then w d r else 0) = (if i d=j r then w d r else 0) +
        ∑ k ∈ range B, bitTerm k (i d) (j r)*w d r := by
    have h₁ := congrArg (· * w d r) (bitSum (hi d hd) (hj r hr))
    simpa only [add_mul,sum_mul,ite_mul,one_mul,zero_mul] using h₁
  rw [sum_congr rfl (fun d hd => sum_congr rfl (he d hd))]
  simp only [sum_add_distrib]
  refine (norm_add_le _ _).trans (le_trans (add_le_add hz ?_) (le_of_eq
    (show K+(B:ℝ)*K = ((B:ℝ)+1)*K by ring)))
  simp_rw [sum_comm (s := R) (t := range B)]
  rw [sum_comm (s := D) (t := range B)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hk k).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

end
end Chowla05.Unbal

/- UnbalFinal05 -/
namespace Chowla05.Unbal
open Chowla02 Polynomial Finset
open Chowla05.Selberg
open scoped Classical
noncomputable section

variable {n d e x b J : ℕ} {mu : R3 → ℤ} {a v : R3 → ℂ}

def value (R : RowData n) (mu : R3 → ℤ) (d e : ℕ) (D : R3) : ℂ :=
  ((3:ℂ)^n)⁻¹ * ∑ U ∈ countMonicBox (n-d), Chowla05.Selberg.guard R.h U * (mu U:ℂ) *
    (Chowla05.Selberg.guard R.h D * R.ψ (D*U) * gamma mu e (fun _ => 1) (R.g (D*U)))

theorem form_eq (R : RowData n) (mu : R3 → ℤ) (e : ℕ) (hd : d ≤ n) :
    R.form (gamma mu d (fun _ => 1)) (gamma mu e (fun _ => 1)) =
      ∑ D ∈ countMonicBox d, value R mu d e D := by
  rw [← cut_gamma mu d,R.form_single hd,singleSum,mul_sum]
  simp only [mul_one,value,RowData.g,mob]

theorem gamma_reindex (mu : R3 → ℤ) (a c : R3 → ℂ) (hd : d ≤ n) :
    (∑ V ∈ countMonicBox n, gamma mu d a V * c V) =
      ∑ T ∈ countMonicBox d, ∑ U ∈ countMonicBox (n-d), a T * (mu U:ℂ) * c (T*U) := by
  rw [← split_sum n d hd (fun T U => a T * (mu U:ℂ) * c (T*U))]
  refine sum_congr rfl fun V hV => ?_
  rw [gamma,sum_mul]
  refine sum_congr rfl fun T hT => ?_
  rw [(sigma_div ((countMonicBox_mem _ _).mp hV).1 (mem_filter.mp hT).1).2.2.1]

/-- Move the residual divisor into the long-variable coefficient. The
    coprimality indicator on the original product remains on both factors. -/
theorem separated (R : RowData n) (mu : R3 → ℤ) (e : ℕ) (hx : x ≤ d) (hd : d ≤ n)
    (a v : R3 → ℂ) :
    (∑ D ∈ countMonicBox x, ∑ T ∈ countMonicBox (d-x), a D*v T*value R mu d e (D*T)) =
      singleSum n x e R.lam R.h mu (fun D => Chowla05.Selberg.guard R.h D * a D)
        (fun V => Chowla05.Selberg.guard R.h V * gamma mu (d-x) v V) (fun _ => 1) R.ψ := by
  let c (D V : R3) := Chowla05.Selberg.guard R.h V * (Chowla05.Selberg.guard R.h D * a D * R.ψ (D*V) *
    gamma mu e (fun _ => 1) (R.g (D*V)))
  have he (D : R3) :
      (∑ V ∈ countMonicBox (n-x), Chowla05.Selberg.guard R.h V * gamma mu (d-x) v V *
        (Chowla05.Selberg.guard R.h D * a D * R.ψ (D*V) * gamma mu e (fun _ => 1) (C R.lam*(D*V)+R.h))) =
      ∑ T ∈ countMonicBox (d-x), ∑ U ∈ countMonicBox (n-d),
        v T * (mu U:ℂ) * c D (T*U) := by
    rw [← show n-x-(d-x)=n-d by omega,← gamma_reindex mu v (c D) (by omega : d-x ≤ n-x)]
    refine sum_congr rfl fun V _ => ?_
    unfold c RowData.g
    ring
  unfold singleSum
  simp_rw [he]
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [value,mul_left_comm (a D*v T) (((3:ℂ)^n)⁻¹)]
  refine congrArg (((3:ℂ)^n)⁻¹ * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun U _ => ?_
  unfold c
  rw [guard_mul R.h T U, guard_mul R.h D T, mul_assoc D T U]
  ring

theorem coeff (R : RowData n) (hmu : IsMobius3 mu)
    (ha : ∀ D, ‖a D‖ ≤ 1) (hv : ∀ V, ‖v V‖ ≤ 1) (x y e : ℕ) :
    (∀ D ∈ countMonicBox x, Chowla05.Selberg.guard R.h D * a D ≠ 0 → IsCoprime D R.h) ∧
    (∀ D ∈ countMonicBox x, ‖Chowla05.Selberg.guard R.h D * a D‖ ≤ ((n:ℝ)+1)^1*tau D^1) ∧
    (∀ V ∈ countMonicBox (n-x), ‖Chowla05.Selberg.guard R.h V * gamma mu y v V‖ ≤ ((n:ℝ)+1)^1*tau V^1) ∧
    (∀ T ∈ countMonicBox e, ‖(1:ℂ)‖ ≤ ((n:ℝ)+1)^1*tau T^1) := by
  have ht (D : R3) : tau D ≤ ((n:ℝ)+1)^1*tau D^1 := by
    rw [pow_one,pow_one]
    exact le_mul_of_one_le_left (tau_nonneg D) (by simp)
  refine ⟨?_,?_,?_,?_⟩
  · intro D _ h
    by_contra hc
    exact h (by simp [Chowla05.Selberg.guard,hc])
  · intro D hd
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (guard_le _ _)).trans (ha _)).trans
      ((one_le_tau ((countMonicBox_mem _ _).mp hd).1).trans (ht _))
  · intro V _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (guard_le _ _)).trans
      (le_trans ?_ (ht V))
    unfold gamma
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_
    · intro T _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (mu_bound hmu _)
    · rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_filter_le _ _)
  · intro T hT
    rw [norm_one]
    exact (one_le_tau ((countMonicBox_mem _ _).mp hT).1).trans (ht _)

theorem short_value (R : RowData n) (hmu : IsMobius3 mu)
    (hx : x ≤ d) (hd : d ≤ n) (hrow : SingleBound n x e 1 J)
    (ha : ∀ D, ‖a D‖ ≤ 1) (hv : ∀ V, ‖v V‖ ≤ 1) :
    ‖∑ D ∈ countMonicBox x, ∑ T ∈ countMonicBox (d-x), a D*v T*value R mu d e (D*T)‖ ≤
      (((n:ℝ)+1)^J)⁻¹ := by
  rw [separated R mu e hx hd]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coeff R hmu ha hv x (d-x) e
  exact hrow _ _ _ _ _ _ _ R.hl R.hh R.hs hmu R.hp h₁ h₂ h₃ h₄

theorem long_value (R : RowData n) (hmu : IsMobius3 mu)
    (hx : x ≤ d) (hd : d ≤ n) (hrow : PrimeBound n x e 1 J)
    (ha : ∀ D, ‖a D‖ ≤ 1) (hv : ∀ V, ‖v V‖ ≤ 1)
    (hp : ∀ D, a D ≠ 0 → Irreducible D) :
    ‖∑ D ∈ countMonicBox x, ∑ T ∈ countMonicBox (d-x), a D*v T*value R mu d e (D*T)‖ ≤
      (((n:ℝ)+1)^J)⁻¹ := by
  rw [separated R mu e hx hd]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coeff R hmu ha hv x (d-x) e
  exact hrow _ _ _ _ _ _ _ R.hl R.hh R.hs hmu R.hp
    (fun D hD h => ⟨h₁ D hD h,hp D (right_ne_zero_of_mul h)⟩) h₂ h₃ h₄

end
end Chowla05.Unbal





namespace Chowla05.Unbal
open Chowla02 Polynomial Finset
open Chowla05.Selberg
open scoped Classical
noncomputable section

variable {n d e x b J L : ℕ} {mu : R3 → ℤ}

/-- One degree can contribute either a large prime or a leading product made up of
    small primes. The comparison of the two boundary ranks costs 2(n+1)+1. -/
theorem degree_bound (R : RowData n) (hmu : IsMobius3 mu)
    (hx : x ≤ d) (hd : d ≤ n)
    (hshort : L ≤ x → x < L+b → SingleBound n x e 1 J)
    (hlong : b < x → PrimeBound n x e 1 J) :
    ‖∑ D ∈ countMonicBox x, ∑ T ∈ countMonicBox (d-x),
        if accept n L b D T then value R mu d e (D*T) else 0‖ ≤
      (((2*(n+1):ℕ):ℝ)+2)*(((n:ℝ)+1)^J)⁻¹ := by
  let K := (((n:ℝ)+1)^J)⁻¹
  let w (D T : R3) : ℂ := if small n L b D ∧ Smooth b T then value R mu d e (D*T) else 0
  let g (D T : R3) : ℂ := if big b D then value R mu d e (D*T) else 0
  have he (D : R3) (hD : D ∈ countMonicBox x) (T : R3) (hT : T ∈ countMonicBox (d-x)) :
      (if accept n L b D T then value R mu d e (D*T) else 0) =
        g D T + if last n D ≤ first n T then w D T else 0 := by
    have hm := ((countMonicBox_mem _ _).mp hD).1
    have ht := ((countMonicBox_mem _ _).mp hT).1
    by_cases hp : big b D
    · have hs : ¬ small n L b D := fun hs => big_not_smooth hm hp hs.2
      simp [accept,w,g,hp,hs]
    · by_cases h : last n D ≤ first n T <;> simp [accept,w,g,hp,before_iff n hm ht,h]
  have hg : ‖∑ D ∈ countMonicBox x, ∑ T ∈ countMonicBox (d-x), g D T‖ ≤ K := by
    by_cases hb : b < x
    · let a (D : R3) : ℂ := if big b D then 1 else 0
      have ha (D : R3) : ‖a D‖ ≤ 1 := by unfold a; split <;> simp
      have hp (D : R3) (h : a D ≠ 0) : Irreducible D := by
        by_cases hh : big b D
        · exact hh.2
        · exact (h (ite_eq_right hh)).elim
      have hh := long_value R hmu hx hd (hlong hb) ha
        (v := fun _ => 1) (fun _ => (norm_one (α := ℂ)).le) hp
      simpa only [a,g,mul_one,ite_mul,one_mul,zero_mul] using hh
    · have hz (D : R3) (hD : D ∈ countMonicBox x) (T : R3) : g D T = 0 :=
        ite_eq_right (fun h => hb (h.1.trans_eq ((countMonicBox_mem _ _).mp hD).2))
      rw [sum_eq_zero (fun D hD => sum_eq_zero (fun T _ => hz D hD T)),norm_zero]
      unfold K
      positivity
  have hw : Bounded (countMonicBox x) (countMonicBox (d-x)) w K := by
    intro a v ha hv
    by_cases h : L ≤ x ∧ x < L+b
    · let a' (D : R3) := if small n L b D then a D else 0
      let v' (T : R3) := if Smooth b T then v T else 0
      have ha' (D : R3) : ‖a' D‖ ≤ 1 := by unfold a'; split; exact ha _; simp
      have hv' (T : R3) : ‖v' T‖ ≤ 1 := by unfold v'; split; exact hv _; simp
      refine le_trans (le_of_eq (congrArg norm ?_))
        (short_value R hmu hx hd (hshort h.1 h.2) ha' hv')
      refine sum_congr rfl fun D _ => sum_congr rfl fun T _ => ?_
      by_cases hs : small n L b D <;> by_cases ht : Smooth b T <;> simp [a',v',w,hs,ht]
    · have hz (D : R3) (hD : D ∈ countMonicBox x) : ¬ small n L b D :=
        fun h₁ => h (((countMonicBox_mem _ _).mp hD).2 ▸ small_degree h₁)
      rw [sum_eq_zero (fun D hD => sum_eq_zero (fun T _ => by simp [w,hz D hD])),norm_zero]
      unfold K
      positivity
  have hcmp := hw.compare (last n) (first n)
    (fun D _ => (last_le n D).trans_lt (rank_lt n))
    (fun T _ => (first_le n T).trans_lt (rank_lt n))
  rw [sum_congr rfl (fun D hD => sum_congr rfl (he D hD))]
  simp only [sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add hg hcmp).trans_eq ?_)
  unfold K
  ring

theorem log_cost (hd : d ≤ n) (hn : 2 ≤ n) :
    ((d+1:ℕ):ℝ)*((((2*(n+1):ℕ):ℝ)+2)*(((n:ℝ)+1)^8)⁻¹) ≤
      (4/(Real.log 2)^4)*(Real.log (n:ℝ)/(n:ℝ))^4 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have hq : ((((2*(n+1):ℕ):ℝ)+2)) ≤ 4*((n:ℝ)+1) := by push_cast; linarith
  calc
    _ ≤ ((n:ℝ)+1)*((4*((n:ℝ)+1))*(((n:ℝ)+1)^8)⁻¹) := by
      exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hd 1)
        (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity) (by positivity)
    _ = 4*(((n:ℝ)+1)^6)⁻¹ := by field_simp
    _ ≤ 4*((n:ℝ)^4)⁻¹ := by
      refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr ?_)
        (by norm_num)
      exact (pow_le_pow_left₀ hp.le (by linarith : (n:ℝ) ≤ n+1) 4).trans
        (pow_le_pow_right₀ (by linarith) (by decide))
    _ = (4/(Real.log 2)^4)*(Real.log 2/(n:ℝ))^4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hg hp.le) _) (by positivity)

theorem form_bound (R : RowData n) (hmu : IsMobius3 mu)
    (hn : 2 ≤ n) (hd : d ≤ n) (hb : d ≤ 2*b) (hL : 0 < L) (hl : L ≤ d)
    (hshort : ∀ x ≤ d, L ≤ x → x < L+b → SingleBound n x e 1 8)
    (hlong : ∀ x ≤ d, b < x → PrimeBound n x e 1 8) :
    ‖R.form (gamma mu d (fun _ => 1)) (gamma mu e (fun _ => 1))‖ ≤
      (4/(Real.log 2)^4)*(Real.log (n:ℝ)/(n:ℝ))^4 := by
  rw [form_eq R mu e hd,decompose hd hb hL hl]
  refine (norm_sum_le _ _).trans ?_
  have h (x : ℕ) (hx : x ∈ range (d+1)) :=
    degree_bound R hmu (Nat.le_of_lt_succ (mem_range.mp hx)) hd
      (hshort x (Nat.le_of_lt_succ (mem_range.mp hx))) (hlong x (Nat.le_of_lt_succ (mem_range.mp hx)))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact log_cost hd hn

end
end Chowla05.Unbal


namespace Chowla05.Unbal
open Chowla02 Polynomial Finset
open Chowla05.Selberg
open scoped Classical

variable {σ : ℝ} {n d e a Y : ℕ} {mu : R3 → ℤ}

theorem choose_scale (hσ : 0 < σ) : ∃ a : ℕ, 1000 ≤ a ∧ 1 ≤ σ*a := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1/σ)
  refine ⟨a+1000,by omega,?_⟩
  push_cast
  linarith [(div_lt_iff₀ hσ).mp ha]

theorem scale (ha : 1000 ≤ a) (n : ℕ) : 1000*(n/a) ≤ n := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ ha).trans (Nat.div_mul_le_self _ _)

/-- Take the short threshold floor(n/a) and split off a unique long
    irreducible factor as soon as its degree exceeds floor(n/8). -/
theorem oriented (R : RowData n) (hmu : IsMobius3 mu) (hσ : 0 < σ) (_hσ' : σ < 1/6)
    (ha : 1000 ≤ a) (has : 1 ≤ σ*a) (hn : a ≤ n)
    (hd : n/a ≤ d) (he : (e:ℝ) < (1/(a:ℝ))*n)
    (hu : (d:ℝ) ≤ (1/6-σ)*n)
    (hpow : (n+1)^Y ≤ 3^(n/a))
    (hrow : ∀ x z : ℕ, (n+1)^Y ≤ 3^x →
      7*(x:ℝ)+6*z ≤ (1-σ/2)*n → SingleBound n x z 1 8)
    (hlarge : ∀ x z : ℕ, n ≤ 8*x → 1000*z ≤ n →
      6*(x:ℝ)+4*z ≤ (1-σ/2)*n → PrimeBound n x z 1 8) :
    ‖R.form (gamma mu d (fun _ => 1)) (gamma mu e (fun _ => 1))‖ ≤
      (4/(Real.log 2)^4)*(Real.log (n:ℝ)/(n:ℝ))^4 := by
  have ha' : 0 < a := by omega
  have hp : (0:ℝ) < a := by exact_mod_cast ha'
  have hs : (1:ℝ)/a ≤ σ := (div_le_iff₀ hp).mpr has
  have heσ := he.trans_le (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n))
  have hs' : (1:ℝ)/a ≤ 1/1000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)
  have he' : 1000*(e:ℝ) ≤ n := by
    linarith [he.trans_le (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg n))]
  have hs₀ := mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) n)
  have hn' : 6*d ≤ n := by exact_mod_cast (show 6*(d:ℝ) ≤ n by linarith)
  have hL : 0 < n/a := Nat.div_pos hn ha'
  refine form_bound (b := n/8) R hmu (by omega) (by omega) (by omega) hL hd ?_ ?_
  · intro x _ hx hy
    apply hrow _ _ (hpow.trans (Nat.pow_le_pow_right (by decide) hx))
    have hx' : 1000*x ≤ 126*n := by have := scale ha n; omega
    have hxr : 1000*(x:ℝ) ≤ 126*n := by exact_mod_cast hx'
    linarith [mul_le_mul_of_nonneg_right _hσ'.le (Nat.cast_nonneg n)]
  · intro x hx hy
    apply hlarge _ _ (by omega) (by exact_mod_cast he')
    have hx' : (x:ℝ) ≤ d := by exact_mod_cast hx
    linarith

end Chowla05.Unbal

namespace Chowla05
open Chowla02 Selberg

theorem unbalanced (hrow : ShortRow) (hlarge : LongRow) (σ : ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1/6) :
    ∃ (ε C : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < C ∧ ∀ n d e : ℕ, n₀ ≤ n →
      min (d:ℝ) e < ε*n → max (d:ℝ) e ≤ (1/6-σ)*n →
      ∀ A : Data n d e, ‖A.val‖ ≤ C*(Real.log (n:ℝ)/(n:ℝ))^4 := by
  obtain ⟨a,ha,has⟩ := Unbal.choose_scale hσ
  have ha' : 0 < a := by omega
  obtain ⟨s,Y,hs⟩ := hrow (σ/2) (by linarith) (by linarith) 1 8
  obtain ⟨t,ht⟩ := hlarge (σ/2) (by linarith) (by linarith) 1 8
  obtain ⟨K,hK,hsmall⟩ := fixed_square (1/6-1/1000) (by norm_num) (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1/a,K+4/(Real.log 2)^4,
    a+s+t+(1+2*(a*(Y+1)))*(a*(Y+1)),by positivity,by positivity,?_⟩
  intro n d e hn he hu A
  have hn' : a ≤ n := by omega
  have hpow : (n+1)^Y ≤ 3^(n/a) := by
    simpa only [one_mul] using divPoly 1 Y a n ha' (by omega)
  by_cases hb : max d e ≤ n/a
  · have hm : 1000*max (d:ℝ) e ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_left 1000 hb).trans (Unbal.scale ha n)
    refine (hsmall n d e (by omega) ?_ A).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    unfold Square
    linarith
  refine le_trans (b := (4/(Real.log 2)^4)*(Real.log (n:ℝ)/(n:ℝ))^4) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity))
  rw [norm_plain A]
  rcases le_total e d with h|h
  · have h' : (e:ℝ) ≤ d := by exact_mod_cast h
    rw [min_eq_right h'] at he
    rw [max_eq_left h'] at hu
    exact Unbal.oriented (frame A) A.hmu hσ hσ' ha has hn' (by omega) he hu hpow
      (fun x z => hs n x z (by omega)) (fun x z => ht n x z (by omega))
  · have h' : (d:ℝ) ≤ e := by exact_mod_cast h
    rw [min_eq_left h'] at he
    rw [max_eq_right h'] at hu
    rw [RowData.form_swap]
    exact Unbal.oriented (frame A).flip A.hmu hσ hσ' ha has hn' (by omega) he hu hpow
      (fun x z => hs n x z (by omega)) (fun x z => ht n x z (by omega))

end Chowla05

/- Complete05 -/
namespace Chowla05

theorem long_row : LongRow := long_row_of_cover Single.long_cover

theorem sieve_bound : Sieve := by
  apply sieve_iff.mpr
  intro σ δ hσ hσ' _ _
  obtain ⟨ε,U,t,hε,hU,hu⟩ := unbalanced short_row long_row σ hσ hσ'
  obtain ⟨B,s,hB,hb⟩ := Selberg.balanced short_row σ ε hσ hσ' hε
  exact full_square (σ := σ) (ε := ε) (s := s) (t := t) hB hU hb hu

theorem task05 : Task05 := remaining_sieve.mpr sieve_bound

end Chowla05
