import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Selberg

/- Adaptation of @zhengjieji, Seven, Parts 017 and 024 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   The moment here is taken on the original cell. Only divisors of
   norm at most the side parameter are needed. -/

open Filter Finset NumberField CMGold Seven
open scoped Classical BigOperators
namespace Twenty
noncomputable section
namespace BoxMoment

lemma small_subproduct {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i ∈ s, 1 ≤ f i) {T : ℕ} (hT : ∏ i ∈ s, f i ≤ T^10) :
    ∃ d ⊆ s, (∏ i ∈ d, f i) ≤ T ∧ s.card ≤ 10*(d.card+1) := by
  let k := s.card / 10
  have hk : k ≤ s.card := Nat.div_le_self _ _
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image (s.powersetCard k)
    (fun d => ∏ i ∈ d, f i) (powersetCard_nonempty.mpr hk)
  obtain ⟨hd',he⟩ := mem_powersetCard.mp hd
  have haux (n : ℕ) (B : Finset ι) (hB : B ⊆ s) (hle : n*k ≤ B.card) :
      (∏ i ∈ d, f i)^n ≤ ∏ i ∈ B, f i := by
    induction n generalizing B with
    | zero =>
      rw [pow_zero]
      exact one_le_prod₀ fun i hi => hp i (hB hi)
    | succ n ih =>
      rw [Nat.succ_mul] at hle
      obtain ⟨a,ha,hk'⟩ := exists_subset_card_eq (show k ≤ B.card by omega)
      rw [pow_succ, ← prod_sdiff ha]
      refine Nat.mul_le_mul (ih _ (sdiff_subset.trans hB) ?_)
        (hmin a (mem_powersetCard.mpr ⟨ha.trans hB,hk'⟩))
      rw [card_sdiff_of_subset ha]
      omega
  refine ⟨d,hd',?_,by unfold k at he; omega⟩
  exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Nat.zero_le _)
    ((haux 10 s Subset.rfl (by unfold k; omega)).trans hT)

def factors (A : Finset (Ideal O)) (x : O) := A.filter fun P => x ∈ P

lemma factors_norm {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) {u : O} (hu : u ≠ 0) :
    (∏ P ∈ factors A u, P.absNorm) ≤ nrm u := by
  let s := factors A u
  have hs (P : Ideal O) (h : P ∈ s) : Prime P := hp P (mem_filter.mp h).1
  have hc : (s : Set (Ideal O)).Pairwise IsCoprime := by
    intro P hP Q hQ h
    let _ := (Ideal.isPrime_of_prime (hs P hP)).isMaximal (hs P hP).ne_zero
    let _ := (Ideal.isPrime_of_prime (hs Q hQ)).isMaximal (hs Q hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal h
  have hd : (∏ P ∈ s, P) ∣ spanI u := by
    rw [Ideal.dvd_iff_le,Ideal.prod_eq_iInf_of_pairwise_isCoprime hc]
    exact le_iInf fun P => le_iInf fun hP =>
      (Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp hP).2
  have hh := absNorm_le_of_dvd (spanI_eq_zero.not.mpr hu) hd
  rw [absNorm_spanI,map_prod] at hh
  exact hh

variable {A : Finset (Ideal O)} {u : O} {T k : ℕ} {R : ℝ}

lemma envelope_base (hp : ∀ P ∈ A, Prime P)
    (hR : (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2*Real.log R) (hr : 0 < R)
    (B : Finset (Ideal O)) :
    selEnvelope A B ≤ 2^((A ∩ B).card) * R^4 := by
  have hb : ∏ P ∈ A, (if P ∈ B then (2:ℝ) else 1) = 2^((A ∩ B).card) := by
    rw [← prod_filter,filter_mem_eq_inter,prod_const]
  rw [← hb]
  refine le_trans (b := ∏ P ∈ A, (if P ∈ B then (2:ℝ) else 1) *
    Real.exp (2 * (1/(Ideal.absNorm P:ℝ)))) ?_ ?_
  · apply prod_le_prod₀ (fun P _ => by positivity)
    intro P hP
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by split <;> norm_num))
    have h : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
    by_cases hx : P ∈ B
    · simp [selAtom,hx]
      nlinarith [show 0 ≤ (P.absNorm:ℝ)⁻¹ by positivity]
    have h' : selCost P ≤ 2 * (1/(P.absNorm:ℝ)) := by
      unfold selCost
      have h₁ : 0 < (P.absNorm:ℝ)-1 := by linarith
      have h₂ : 0 < (P.absNorm:ℝ) := by linarith
      field_simp
      linarith
    simp only [selAtom,ite_eq_right hx,abs_of_pos (selCost_pos (hp _ hP)),one_mul]
    linarith
  · rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => by split <;> norm_num)
    rw [← Real.exp_log hr,← Real.exp_nat_mul]
    push_cast
    rw [Real.exp_le_exp]
    linarith

def count (A : Finset (Ideal O)) (T k : ℕ) (x : O) :=
  ∑ d ∈ selPack A T, ((2:ℝ)^(10*k))^d.card * if ∀ P ∈ d, x ∈ P then 1 else 0

lemma count_nonneg (A : Finset (Ideal O)) (T k : ℕ) (x : O) : 0 ≤ count A T k x :=
  sum_nonneg fun _ _ => by split <;> positivity

lemma envelope_count (hp : ∀ P ∈ A, Prime P) (hu : u ≠ 0) (hn : nrm u ≤ T^10)
    (hR : (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2*Real.log R) (hr : 0 < R) (k : ℕ) :
    selEnvelope A (factors A u)^k ≤ 2^(10*k) * R^(4*k) * count A T k u := by
  let B := factors A u
  have hs : B ⊆ A := filter_subset _ _
  obtain ⟨d,hd,h₁,h₂⟩ := small_subproduct B Ideal.absNorm
    (fun i hi => absNorm_pos (hp _ (hs hi)).ne_zero) ((factors_norm hp hu).trans hn)
  have hh : d ∈ selPack A T := mem_filter.mpr ⟨mem_powerset.mpr (hd.trans hs),h₁⟩
  have he : ((2:ℝ)^(10*k))^d.card ≤ count A T k u := by
    unfold count
    convert single_le_sum (f := fun d : Finset (Ideal O) =>
      ((2:ℝ)^(10*k))^d.card * if ∀ P ∈ d, u ∈ P then (1:ℝ) else 0)
        (fun i _ => by split <;> positivity) hh using 1
    rw [ite_eq_left (fun P hP => (mem_filter.mp (hd hP)).2),mul_one]
  have hb := envelope_base hp hR hr B
  rw [inter_eq_right.mpr hs] at hb
  apply (pow_le_pow_left₀ (zero_le_one.trans (selEnvelope_ge_one _ _)) hb k).trans
  rw [mul_pow,← pow_mul,← pow_mul,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.mul_le_mul_right k h₂])

def fee (k : ℕ) := 10*k+4*k+1+2*2^(10*k)

theorem euler (_hp : ∀ P ∈ A, Prime P)
    (hR : (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2*Real.log R) (hr : 0 < R) (k : ℕ) :
    ∑ d ∈ selPack A T, ((2:ℝ)^(10*k))^d.card * ∏ P ∈ d, 1/(P.absNorm:ℝ) ≤
      R^(2*2^(10*k):ℕ) := by
  let U : ℝ := 2^(10*k)
  let f (P : Ideal O) := U * (1/(P.absNorm:ℝ))
  calc
    _ = ∑ d ∈ selPack A T, ∏ P ∈ d, f P := by simp [f, U, prod_mul_distrib]
    _ ≤ ∑ d ∈ A.powerset, ∏ P ∈ d, f P := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_
      exact fun _ _ _ => prod_nonneg fun _ _ => by unfold f U; positivity
    _ = ∏ P ∈ A, (f P + 1) := (prod_add_one _).symm
    _ ≤ ∏ P ∈ A, Real.exp (f P) := prod_le_prod₀
      (fun _ _ => by unfold f U; positivity) fun _ _ => Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum,← Real.exp_log hr,← Real.exp_nat_mul,Real.exp_le_exp]
      unfold f
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left hR (show 0 ≤ U by unfold U; positivity)).trans_eq
      unfold U
      push_cast
      ring

end BoxMoment

namespace ConeSelection
open Twenty.WedgeGrid BoxMoment
variable {m T h l d r n : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

noncomputable local instance envelopeFintype (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

def BoxCRT (A : Finset (Ideal O)) (d l r : ℕ) : Prop :=
  ∀ D ∈ selPack A T, CRTApprox (q.selSamples d l r) (q.selPay d) SelField selBase D 1

lemma sample_count {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hc : q.BoxCRT A d l r) (k : ℕ) (a : O) {R : ℝ} (hr : 0 < R)
    (hR : ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ 2*Real.log R) :
    (∑ b ∈ q.selSamples d l r, q.selPay d b * BoxMoment.count A T k (selPoint b + a)) ≤
      2 * R^(2*2^(10*k):ℕ) := by
  unfold BoxMoment.count
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (euler (T:=T) hp hR hr k) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  have h₁ : D ⊆ A := mem_powerset.mp (mem_filter.mp hD).1
  have h₂ := (abs_le.mp (hc D hD (fun P => selRes P (-a)))).2
  have h₃ (b : O × CubeDraw l r) : (∀ P ∈ D, selBase b P = selRes P (-a)) ↔
      ∀ P ∈ D, selPoint b + a ∈ P := by
    unfold selBase
    exact forall_congr' fun P => forall_congr' fun hP => by rw [selRes_eq (hp P (h₁ hP)),sub_neg_eq_add]
  have h₄ : (∏ P ∈ D, 1 / (Fintype.card (SelField P) : ℝ)) =
      ∏ P ∈ D, 1/(P.absNorm:ℝ) :=
    prod_congr rfl fun P hP => by rw [selField_card (hp _ (h₁ hP))]
  simp_rw [h₃,h₄] at h₂
  simp_rw [← mul_assoc,mul_comm (q.selPay d _),mul_assoc]
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma cell_count {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hc : q.BoxCRT A d l r) (hd : 0 < d) (hl : 0 < l) (k : ℕ) (a : O) {R : ℝ} (hr : 0 < R)
    (hR : ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ 2*Real.log R) :
    (∑ x ∈ q.cell.filter (· ∈ q.lattice), BoxMoment.count A T k (x + a)) ≤
      q.selPrice d l r * (2 * R^(2*2^(10*k):ℕ)) := by
  let n := h+2*d+1
  let s := (slideCell h d q.n).filter (· ∈ q.lattice)
  have hn : h + 2*d < n := Nat.lt_succ_self _
  have hs : q.cell.filter (· ∈ q.lattice) ⊆ s := by
    apply filter_subset_filter
    intro x hx
    exact slideCell_mem.mpr fun i => by have := coneCell_mem.mp hx i; omega
  let f := Function.invFunOn (gridMap n) (↑s : Set O)
  have he (x : O) (hx : x ∈ s) : f (gridMap n x) = x := by
    refine Set.InjOn.leftInvOn_invFunOn (s := (↑s : Set O)) (f := gridMap n) ?_ hx
    intro x hx y hy
    exact slideCell_inj q.n hn (mem_filter.mp hx).1 (mem_filter.mp hy).1
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => count_nonneg _ _ _ _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.sample_count hp hc k a hr hR)
    (q.selPrice_pos hd).le)
  have hdom := q.sel_dom (r:=r) f selPoint (fun x _ hx hx' => he _ (mem_filter.mpr ⟨hx,hx'⟩))
    hn hl hd (fun x => BoxMoment.count A T k (x+a)) (fun _ => count_nonneg _ _ _ _)
  refine le_trans (le_of_eq ?_) hdom
  change _ = ∑ x ∈ s.image (gridMap n), BoxMoment.count A T k (f x+a)
  rw [sum_image]
  · exact sum_congr rfl fun x hx => by rw [he x hx]
  intro x hx y hy hxy
  exact (he x hx).symm.trans ((congrArg f hxy).trans (he y hy))

lemma cell_norm {x : O} (hx : x ∈ q.cell) (hT : 0 < T) (hc : 0 < c) (hC : 0 < C)
    (hs : (C*8)^8 ≤ (T:ℝ)^2) (j : Fin 4) :
    x + shiftedPosition z q.b₀ j ≠ 0 ∧ nrm (x + shiftedPosition z q.b₀ j) ≤ T^10 := by
  have hb := q.hbal x hx (x + shiftedPosition z q.b₀ j) (by
    rw [add_sub_cancel_left]; exact q.hpositions j)
  have h₀ := nrm_lower_of_le_emb (by positivity : 0 ≤ c*(8*T:ℝ)) (fun w => (hb.2 w).1)
  have h₁ := nrm_upper_of_emb_le (by positivity : 0 ≤ C*(8*T:ℝ)) (fun w => (hb.2 w).2)
  rw [deg_eq,cone_degree] at h₀ h₁
  constructor
  · intro he
    have : 0 < (nrm (x + shiftedPosition z q.b₀ j):ℝ) := lt_of_lt_of_le (by positivity) h₀
    rw [nrm_eq_zero.mpr he, Nat.cast_zero] at this
    exact lt_irrefl _ this
  · rw [← mul_assoc,mul_pow] at h₁
    exact_mod_cast h₁.trans ((mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (T:ℝ)^8)).trans_eq
      (pow_add (T:ℝ) 2 8).symm)

theorem cell_envelope {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hcrt : q.BoxCRT A d l r) (hd : 0 < d) (hl : 0 < l) (k : ℕ) (j : Fin 4) {R : ℝ} (hr : 2 ≤ R)
    (hR : ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ 2*Real.log R)
    (hT : 0 < T) (hc : 0 < c) (hC : 0 < C) (hs : (C*8)^8 ≤ (T:ℝ)^2) :
    (∑ x ∈ q.cell.filter (· ∈ q.lattice),
      selEnvelope A (factors A (x + shiftedPosition z q.b₀ j))^k) ≤
      q.selPrice d l r * R^fee k := by
  have hpos : 0 < R := by linarith
  have hb := q.cell_count hp hcrt hd hl k (shiftedPosition z q.b₀ j) hpos hR
  refine le_trans (sum_le_sum fun x hx => envelope_count hp
    (q.cell_norm (mem_filter.mp hx).1 hT hc hC hs j).1
    (q.cell_norm (mem_filter.mp hx).1 hT hc hC hs j).2 hR hpos k) ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have := q.selPrice_pos (l:=l) (r:=r) hd
  refine le_trans (b := R^(10*k) * R^(4*k) * (q.selPrice d l r * (R * R^(2*2^(10*k):ℕ)))) ?_ ?_
  · gcongr
  rw [fee,pow_add,pow_add,pow_add]
  exact le_of_eq (by ring)

end ConeSelection
end
end Twenty
