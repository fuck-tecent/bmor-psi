import Conjectures.Goldbach.TgfqtLong.Stepanov

/- SingleJet -/
/- The one-variable character-three construction applies the Hasse derivative
   expansion identity from the verified Stepanov module. -/
namespace Chowla05.Inverse
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {S : Finset K} {f g : K[X]} {k L c d i q h n : ℕ}

/-- On S the k-th normalized derivative has a representative of small degree. -/
def Slot (S : Finset K) (k d : ℕ) (f : K[X]) : Prop :=
  ∃ P : K[X], P.natDegree ≤ d+3*k ∧
    ∀ x ∈ S, P.eval x = x^(3*k)*(hasseDeriv k f).eval x

def Jets (S : Finset K) (L d : ℕ) (f : K[X]) : Prop := ∀ k < L, Slot S k d f

theorem Slot.zero (h : hasseDeriv k f = 0) : Slot S k d f :=
  ⟨0,by simp,by simp [h]⟩

theorem Slot.add (hf : Slot S k d f) (hg : Slot S k d g) : Slot S k d (f+g) := by
  obtain ⟨P,hp,hP⟩ := hf
  obtain ⟨Q,hq,hQ⟩ := hg
  exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hp hq),
    fun x hx => by rw [map_add,eval_add,eval_add,hP x hx,hQ x hx,mul_add]⟩

theorem Slot.sum {ι : Type} (T : Finset ι) (F : ι → K[X])
    (h : ∀ i ∈ T, Slot S k d (F i)) : Slot S k d (∑ i ∈ T, F i) := by
  choose! P hp hP using h
  refine ⟨∑ i ∈ T, P i,natDegree_sum_le_of_forall_le _ _ hp,?_⟩
  intro x hx
  rw [map_sum,eval_finsetSum,eval_finsetSum,mul_sum]
  exact sum_congr rfl fun i hi => hP i hi x hx

theorem Jets.mul (hf : Jets S L c f) (hg : Jets S L d g) : Jets S L (c+d) (f*g) := by
  intro k hk
  have hp (z : ℕ × ℕ) (hz : z ∈ antidiagonal k) :
      ∃ P : K[X], P.natDegree ≤ c+d+3*k ∧ ∀ x ∈ S,
        P.eval x = x^(3*k)*(hasseDeriv z.1 f * hasseDeriv z.2 g).eval x := by
    have h := mem_antidiagonal.mp hz
    obtain ⟨P,hp,hP⟩ := hf z.1 (by omega)
    obtain ⟨Q,hq,hQ⟩ := hg z.2 (by omega)
    refine ⟨P*Q,(natDegree_mul_le_of_le hp hq).trans (by omega),?_⟩
    intro x hx
    rw [eval_mul,hP x hx,hQ x hx,eval_mul,← h,mul_add,pow_add]
    ring
  choose! R hr hR using hp
  refine ⟨∑ z ∈ antidiagonal k, R z,natDegree_sum_le_of_forall_le _ _ hr,?_⟩
  intro x hx
  rw [hasseDeriv_mul,eval_finsetSum,eval_finsetSum,mul_sum]
  exact sum_congr rfl fun i hi => hR i hi x hx

theorem jets_monomial (S : Finset K) (L i : ℕ) (a : K) : Jets S L i (monomial i a) := by
  intro k _
  refine ⟨X^(3*k) * hasseDeriv k (monomial i a),?_,fun _ _ => by rw [eval_mul,eval_pow,eval_X]⟩
  rw [hasseDeriv_monomial]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact (Nat.add_le_add_left (natDegree_monomial_le _) _).trans (by omega)

theorem jets_X (S : Finset K) (L i : ℕ) : Jets S L i (X^i) := by
  simpa only [← C_mul_X_pow_eq_monomial,map_one,one_mul] using jets_monomial S L i 1

theorem Jets.pow (hf : Jets S L c f) (s : ℕ) : Jets S L (s*c) (f^s) := by
  induction s with
  | zero => simpa using jets_X S L 0
  | succ s ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hf

variable [CharP K 3]

theorem monomial_zero (a : K) (hh : h = 3^i) (hn : h ∣ n) (hk : ¬h ∣ k) :
    hasseDeriv k (monomial n a) = 0 := by
  obtain ⟨v,rfl⟩ := hn
  subst h
  have he : monomial (3^i*v) a = expand K (3^i) (C a * X^v) := by
    rw [map_mul,expand_C,map_pow,expand_X,← pow_mul,C_mul_X_pow_eq_monomial]
  rw [he,TgfqtLongProof.Stepanov.Polynomial.hasseDeriv_expand_char_pow,
    ite_eq_right hk]

variable [Fintype K]

theorem jets_card (S : Finset K) (hq : q = Fintype.card K)
    (he : q = 3^i) (hL : L ≤ q) (j : ℕ) : Jets S L j (X^(q*j)) := by
  intro k hk
  by_cases hz : k = 0
  · subst k
    refine ⟨X^j,by simp,fun x _ => ?_⟩
    simp only [hasseDeriv_zero',eval_pow,eval_X,pow_mul,hq,FiniteField.pow_card,mul_zero,
      pow_zero,one_mul]
  apply Slot.zero
  have hv := monomial_zero (1:K) he (dvd_mul_right q j) (k := k)
    (fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h).not_gt (hk.trans_le hL))
  simpa only [← C_mul_X_pow_eq_monomial,map_one,one_mul] using hv

/-- Both exponents q-2h and q+h obey this bound. Positive derivatives
of order k vanish unless h divides k, allowing one factor x^q to be reduced. -/
theorem slot_power (S : Finset K) (a : K) (hq : q = Fintype.card K)
    (hh : h = 3^i) (hn : h ∣ n) (hn₁ : q ≤ n+2*h) (hn₂ : n ≤ q+h)
    (hk : 0 < k) : Slot S k 1 (monomial n a) := by
  by_cases hv : h ∣ k
  · have hle := Nat.le_of_dvd hk hv
    let m := 3*k+(n-k)-q
    have hm : m+q = 3*k+(n-k) := by unfold m; omega
    refine ⟨monomial (m+1) (((n.choose k : ℕ):K)*a),
      (natDegree_monomial_le _).trans (by omega),fun x _ => ?_⟩
    have hpow : x^(m+1) = x^(3*k)*x^(n-k) := by
      rw [← pow_add,← hm,pow_add x m q,pow_succ x m,show x^q = x by rw [hq,FiniteField.pow_card]]
    rw [hasseDeriv_monomial,eval_monomial,eval_monomial,hpow]
    ring
  exact Slot.zero (monomial_zero a hh hn hv)

end Chowla05.Inverse

namespace Chowla05.Inverse
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {S : Finset K} {e q Q L : ℕ}

/-- The numerator after clearing the trace expression by X^d. -/
noncomputable def numerator (e d : ℕ) (a b c : K) : K[X] :=
  (∑ i ∈ range (e+1),
    (monomial (d-2*3^i) (a^(3^i)) + monomial (d+3^i) (b^(3^i)))) + monomial d (-c)

theorem factor_num (hQ : Q = 3^e) (a b c : K) :
    numerator e (3*Q) a b c = X^Q * numerator e (2*Q) a b c := by
  have shift (j : ℕ) (z : K) : (X:K[X])^Q * monomial j z = monomial (Q+j) z := by
    rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,mul_left_comm,pow_add]
  unfold numerator
  rw [mul_add,mul_sum,shift,show Q+2*Q = 3*Q by omega]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hv : 3^i ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [mul_add,shift,shift,show Q+(2*Q-2*3^i) = 3*Q-2*3^i by omega,
    show Q+(2*Q+3^i) = 3*Q+3^i by omega]

theorem low_num (hQ : Q = 3^e) (a b c : K) :
    (numerator e (2*Q) a b c).eval 0 = a^Q := by
  have hp : 0 < Q := by rw [hQ]; positivity
  rw [numerator,eval_add,eval_finsetSum,sum_eq_single_of_mem e (mem_range.mpr (Nat.lt_succ_self e))]
  · have h₀ : 2*Q ≠ 0 := by omega
    have h₁ : 2*Q+Q ≠ 0 := by omega
    simp only [eval_add,eval_monomial,← hQ,Nat.sub_self,pow_zero,zero_pow h₀,
      zero_pow h₁,mul_one,mul_zero,add_zero]
  intro i hi he
  have hv : 3^i < Q := by
    rw [hQ]
    apply Nat.pow_lt_pow_right (by decide)
    have := mem_range.mp hi
    omega
  have h₀ : 2*Q-2*3^i ≠ 0 := by omega
  have h₁ : 2*Q+3^i ≠ 0 := by omega
  simp only [eval_add,eval_monomial,zero_pow h₀,zero_pow h₁,mul_zero,add_zero]

theorem degree_num (hQ : Q = 3^e) (a b c : K) :
    (numerator e (3*Q) a b c).natDegree ≤ 4*Q := by
  unfold numerator
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hv : 3^i ≤ Q := by
    rw [hQ]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_monomial_le _).trans (by omega)) ((natDegree_monomial_le _).trans (by omega)))

variable [CharP K 3] [Fintype K]

set_option maxHeartbeats 800000 in
theorem jet_num (hQ : Q = 3^e) (hq : 3*Q = Fintype.card K)
    (a b c : K) (hz : ∀ x ∈ S, (numerator e (3*Q) a b c).eval x = 0) :
    Jets S L 1 (numerator e (3*Q) a b c) := by
  intro k _
  by_cases hk : k = 0
  · subst k
    exact ⟨0, by simp, fun x hx => by rw [hasseDeriv_zero',hz x hx,mul_zero,eval_zero]⟩
  have hk' := Nat.pos_of_ne_zero hk
  refine Slot.add (Slot.sum _ _ (fun i hi => ?_))
    (slot_power _ _ hq (show 1 = 3^0 by rfl) (one_dvd _) (by omega) (by omega) hk')
  have hie := Nat.le_of_lt_succ (mem_range.mp hi)
  have hv : 3^i ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_right (by decide) hie
  have hu : 3^i ∣ 3*Q := dvd_mul_of_dvd_right (by rw [hQ]; exact pow_dvd_pow 3 hie) _
  exact Slot.add
    (slot_power (i := i) _ _ hq rfl (Nat.dvd_sub hu (dvd_mul_left _ _)) (by omega) (by omega) hk')
    (slot_power (i := i) _ _ hq rfl (dvd_add hu (dvd_refl _)) (by omega) (by omega) hk')

variable [Algebra (ZMod 3) K]

noncomputable def level (a b : K) (c : ZMod 3) : Finset K :=
  (univ.erase 0).filter fun x => Algebra.trace (ZMod 3) K (a/x^2+b*x) = c

set_option maxHeartbeats 800000 in
theorem trace_eval (hQ : Q = 3^e) (he : Module.finrank (ZMod 3) K = e+1)
    (a b : K) (c : ZMod 3) {x : K} (hx : x ∈ level a b c) :
    (numerator e (3*Q) a b (algebraMap (ZMod 3) K c)).eval x = 0 := by
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  have hx₀ : x ≠ 0 := (mem_erase.mp hx).1
  have ht := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) K (a/x^2+b*x)
  rw [hc,he,Nat.card_eq_fintype_card,ZMod.card] at ht
  have hsum (i : ℕ) (hi : i ∈ range (e+1)) :
      (monomial (3*Q-2*3^i) (a^(3^i)) + monomial (3*Q+3^i) (b^(3^i))).eval x =
        x^(3*Q)*(a/x^2+b*x)^(3^i) := by
    have hv : 3^i ≤ Q := by
      rw [hQ]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))
    have hm : x^(3*Q-2*3^i) * x^(2*3^i) = x^(3*Q) := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [eval_add,eval_monomial,eval_monomial,add_pow_char_pow _ _ 3 i,div_pow,
      ← pow_mul,mul_pow,pow_add,mul_add]
    congr 1
    · rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ hx₀),mul_assoc,hm,mul_comm]
    · ring
  rw [numerator,eval_add,eval_finsetSum,sum_congr rfl hsum,← mul_sum,← ht,eval_monomial]
  ring

end Chowla05.Inverse

namespace Chowla05.Inverse
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {ι : Type} [Fintype ι] {S : Finset K} {d W L A : ℕ}

theorem smul_coeff (a : K) (f : K[X]) (i : ℕ) : (a • f).coeff i = a • f.coeff i :=
  AddMonoidAlgebra.coeff_smul_apply ..

/-- Pigeonholing the coefficient arrays gives a homogeneous solution over
the original field, with no passage to an extension. -/
theorem coefficients [Fintype K] (g : ι → Fin L → K[X]) (hd : ∀ i k, (g i k).natDegree < W)
    (h : L*W < Fintype.card ι) :
    ∃ v : ι → K, (∃ i, v i ≠ 0) ∧ ∀ k : Fin L, (∑ i, v i • g i k) = 0 := by
  let A (v : ι → K) (k : Fin L) := ∑ i, v i • g i k
  let f (v : ι → K) (k : Fin L) (j : Fin W) := (A v k).coeff j
  have hsize : Fintype.card (Fin L → Fin W → K) < Fintype.card (ι → K) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,mul_comm W]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card h
  obtain ⟨v,u,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hsize
  have high (v : ι → K) (k : Fin L) (n : ℕ) (hn : W ≤ n) : (A v k).coeff n = 0 := by
    rw [show A v k = ∑ i, v i • g i k from rfl,finsetSum_coeff]
    exact sum_eq_zero fun i _ => by
      rw [smul_coeff,coeff_eq_zero_of_natDegree_lt ((hd i k).trans_le hn),smul_zero]
  refine ⟨fun i => v i - u i,?_,?_⟩
  · by_contra! hh
    exact hne (funext fun i => sub_eq_zero.mp (hh i))
  intro k
  simp only [sub_smul,sum_sub_distrib,sub_eq_zero]
  change A v k = A u k
  ext j
  by_cases hj : j < W
  · exact congrFun (congrFun he k) ⟨j,hj⟩
  rw [high _ _ _ (by omega), high _ _ _ (by omega)]

/-- Distinct orders at zero give independence of all shifted blocks. -/
theorem independent (P : ι → K[X]) (w : ι → ℕ) (hw : Function.Injective w)
    (hf : ∀ i, ∃ Q : K[X], P i = Q*X^(w i) ∧ Q.eval 0 ≠ 0)
    (v : ι → K) (hne : ∃ i, v i ≠ 0) : (∑ i, v i • P i) ≠ 0 := by
  let T := univ.filter (fun i => v i ≠ 0)
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,hle⟩ := exists_min_image T w ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  intro hz
  have he := congrArg (fun R : K[X] => R.coeff (w j)) hz
  rw [finsetSum_coeff,sum_eq_single_of_mem j (mem_univ j),coeff_zero] at he
  · obtain ⟨Q,hQ,hq⟩ := hf j
    have hc : (P j).coeff (w j) = Q.eval 0 := by
      rw [hQ,← coeff_zero_eq_eval_zero,← coeff_mul_X_pow Q (w j) 0,zero_add]
    rw [smul_coeff,hc,smul_eq_mul] at he
    exact mul_ne_zero (mem_filter.mp hj).2 hq he
  intro l _ hl
  by_cases h : v l = 0
  · rw [h,zero_smul,coeff_zero]
  have hlt := lt_of_le_of_ne (hle l (mem_filter.mpr ⟨mem_univ _,h⟩))
    (fun h' => hl (hw h'.symm))
  obtain ⟨Q,hQ,_⟩ := hf l
  rw [smul_coeff,hQ,X_pow_dvd_iff.mp (dvd_mul_left (X^(w l)) Q) (w j) hlt,
    smul_zero]

/-- Degree bound from simultaneous Hasse vanishing. -/
theorem multiplicity {P : K[X]} (hP : P ≠ 0)
    (h : ∀ x ∈ S, ∀ k < L, (hasseDeriv k P).eval x = 0) : L*S.card ≤ P.natDegree := by
  have divides (x : K) (hx : x ∈ S) : (X-C x)^L ∣ P := by
    have ht : X^L ∣ taylor x P := X_pow_dvd_iff.mpr (fun k hk => by
      rw [taylor_coeff]; exact h x hx k hk)
    obtain ⟨R,hr⟩ := ht
    have he := congrArg (taylor (-x)) hr
    rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,C_neg,
      ← sub_eq_add_neg] at he
    exact ⟨_,he⟩
  have product : (∏ x ∈ S, (X-C x)^L) ∣ P :=
    prod_dvd_of_coprime (fun x _ y _ hxy =>
      (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))).pow)
      divides
  have hd := natDegree_le_of_dvd product hP
  rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow L] at hd
  simpa [Nat.mul_comm] using hd

theorem stepanov [Fintype K] (hz : ∀ x ∈ S, x ≠ 0)
    (P : ι → K[X]) (w : ι → ℕ) (hw : Function.Injective w)
    (hf : ∀ i, ∃ Q : K[X], P i = Q*X^(w i) ∧ Q.eval 0 ≠ 0)
    (hg : ∀ i, (P i).natDegree ≤ A)
    (h : L*(d+3*L) < Fintype.card ι) (hj : ∀ i, Jets S L d (P i)) :
    L*S.card ≤ A := by
  have ht (i : ι) (k : Fin L) := hj i k.val k.isLt
  unfold Slot at ht
  choose R hr hR using ht
  obtain ⟨v,hv,he⟩ := coefficients R (W := d+3*L)
    (fun i k => (hr i k).trans_lt (by have := k.isLt; omega)) h
  refine (multiplicity (S := S) (L := L) (independent P w hw hf v hv) ?_).trans
    (natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_smul_le _ _).trans (hg i)))
  intro x hx k hk
  have hne := pow_ne_zero (3*k) (hz x hx)
  apply (mul_eq_zero.mp (show x^(3*k)*(hasseDeriv k (∑ i, v i • P i)).eval x = 0 from ?_)).resolve_left hne
  rw [map_sum,eval_finsetSum,mul_sum]
  have he' := congrArg (fun F : K[X] => F.eval x) (he ⟨k,hk⟩)
  rw [eval_finsetSum,eval_zero] at he'
  refine (sum_congr rfl ?_).trans he'
  intro i _
  rw [map_smul,eval_smul,eval_smul,hR i ⟨k,hk⟩ x hx,smul_eq_mul,smul_eq_mul,mul_left_comm]

end Chowla05.Inverse

namespace Chowla05.Inverse
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]
  {e Q J L : ℕ}

abbrev Idx (Q J : ℕ) := Fin Q × Fin J × Fin 3

def order (i : Idx Q J) := i.1.val+3*Q*i.2.1.val+Q*i.2.2.val

theorem order_inj (Q J : ℕ) : Function.Injective (order (Q := Q) (J := J)) := by
  rintro ⟨i,j,s⟩ ⟨i',j',s'⟩ he
  have heq : i.val+Q*(3*j.val+s.val) = i'.val+Q*(3*j'.val+s'.val) := by
    convert he using 1 <;> simp only [order] <;> ring
  have hi := congrArg (fun n : ℕ => n % Q) heq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt] at hi
  have he' := Nat.eq_of_mul_eq_mul_left (show 0 < Q by omega)
    (Nat.add_left_cancel (hi ▸ heq : i'.val+Q*(3*j.val+s.val) = i'.val+Q*(3*j'.val+s'.val)))
  have hj : j.val = j'.val := by omega
  have hs : s.val = s'.val := by omega
  exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hs))

theorem level_degree (hQ : Q = 3^e) (he : Module.finrank (ZMod 3) K = e+1)
    (hq : 3*Q = Fintype.card K)
    (a b : K) (c : ZMod 3) (ha : a ≠ 0) (hl : L ≤ 3*Q)
    (hd : L*(Q+J+3*L) < Q*(J*3)) :
    L*(level a b c).card ≤ (3*Q)*(J+3) := by
  let z := algebraMap (ZMod 3) K c
  let F := numerator e (3*Q) a b z
  let P (i : Idx Q J) := (X:K[X])^i.1.val * X^(3*Q*i.2.1.val) * F^i.2.2.val
  have hq' : 3*Q = 3^(e+1) := by rw [pow_succ,hQ,mul_comm]
  have hjet : Jets (level a b c) L 1 F :=
    jet_num hQ hq a b z (fun _ hx => trace_eval hQ he a b c hx)
  refine stepanov (S := level a b c) (d := Q+J) (fun _ hx => (mem_erase.mp (mem_filter.mp hx).1).1)
    P order (order_inj Q J) ?_ ?_ ?_ ?_
  · rintro ⟨i,j,s⟩
    refine ⟨numerator e (2*Q) a b z ^ s.val,?_,?_⟩
    · simp only [P,F,factor_num hQ,order,mul_pow,pow_add,pow_mul]
      ring
    rw [eval_pow,low_num hQ]
    exact pow_ne_zero _ (pow_ne_zero _ ha)
  · rintro ⟨i,j,s⟩
    change ((X:K[X])^i.val * X^(3*Q*j.val) * F^s.val).natDegree ≤ _
    refine (natDegree_mul_le_of_le natDegree_mul_le
      (natDegree_pow_le_of_le _ (degree_num hQ a b z))).trans ?_
    rw [natDegree_X_pow,natDegree_X_pow]
    nlinarith [i.isLt,j.isLt,s.isLt]
  · simpa only [Idx,Fintype.card_prod,Fintype.card_fin] using hd
  rintro ⟨i,j,s⟩ k hk
  have h₀ := (jets_X (level a b c) L i.val).mul (jets_card _ hq hq' hl j.val)
  obtain ⟨R,hR,hr⟩ := (h₀.mul (hjet.pow s.val)) k hk
  exact ⟨R,hR.trans (by omega),hr⟩

theorem parameters {q : ℕ} (hq : 400 ≤ q) (hQ : 3*Q = q) :
    ∃ J L : ℕ, 1 ≤ J ∧ L = 3*J-1 ∧ L ≤ q ∧
      L*(Q+J+3*L) < Q*(J*3) ∧ q < (20*L)^2 := by
  let J := q.sqrt/10
  let L := 3*J-1
  have hs : 20 ≤ q.sqrt := Nat.le_sqrt.mpr hq
  have ht := Nat.sqrt_le_self q
  have hu : 1 ≤ J := by unfold J; omega
  have hi : L+1 = 3*J := by unfold L; omega
  refine ⟨J,L,hu,rfl,by unfold L J; omega,?_,?_⟩
  · have hj : 10*J ≤ q.sqrt := by unfold J; omega
    have hm := (Nat.mul_le_mul hj hj).trans (Nat.sqrt_le q)
    nlinarith [congrArg (fun n : ℕ => n*Q) hi,congrArg (fun n : ℕ => n*J) hi,
      congrArg (fun n : ℕ => n*L) hi]
  exact Nat.sqrt_lt'.mp (by unfold L J; omega)

theorem level_upper_aux {q J L M : ℕ} (hj : 1 ≤ J)
    (hl : L = 3*J-1) (hs : q < (20*L)^2)
    (hm : L*M ≤ q*(J+3)) :
    (M:ℝ) ≤ (q:ℝ)/3 + 100*Real.sqrt q := by
  have hl' : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hl'' : (L:ℝ)+1 = 3*J := by exact_mod_cast (by omega : L+1 = 3*J)
  have hm' : (L:ℝ)*M ≤ (q:ℝ)*(J+3) := by exact_mod_cast hm
  have hs' : (q:ℝ) < (20*(L:ℝ))^2 := by exact_mod_cast hs
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hu : Real.sqrt q ≤ 20*(L:ℝ) := by nlinarith
  have hv := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (q:ℝ))
  apply (mul_le_mul_iff_right₀ hl').mp
  nlinarith [congrArg (fun y : ℝ => y*q) hl'']

theorem level_upper (a b : K) (c : ZMod 3) (ha : a ≠ 0) :
    ((level a b c).card:ℝ) ≤ (Fintype.card K:ℝ)/3 + 100*Real.sqrt (Fintype.card K) := by
  let q := Fintype.card K
  by_cases hs : 400 ≤ q
  · have hc₀ : q = 3^(Module.finrank (ZMod 3) K) := by
      unfold q
      rw [Module.card_eq_pow_finrank (K := ZMod 3),ZMod.card]
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank (ZMod 3) K ≠ 0 by
      intro hz; rw [hz,pow_zero] at hc₀; omega)
    have hq : 3*3^e = q := by
      unfold q
      rw [Module.card_eq_pow_finrank (K := ZMod 3),ZMod.card,he,pow_succ,mul_comm]
    obtain ⟨J,L,hj,hl,hle,hd,hh⟩ := parameters hs hq
    apply level_upper_aux hj hl hh
    have hc := level_degree rfl he hq a b c ha (hle.trans_eq hq.symm) hd
    rw [hq] at hc
    exact hc
  have h₀ : (q:ℝ) < 400 := by exact_mod_cast Nat.lt_of_not_ge hs
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have h₂ := Real.sqrt_nonneg (q:ℝ)
  have h₃ : Real.sqrt q ≤ 20 := by nlinarith
  have hb : ((level a b c).card:ℝ) ≤ q := by exact_mod_cast card_le_univ _
  change _ ≤ (q:ℝ)/3 + 100*Real.sqrt q
  nlinarith

end Chowla05.Inverse

namespace Chowla05.Inverse
open Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]

noncomputable def trChar (a : K) : AddChar K ℂ where
  toFun x := ZMod.stdAddChar (Algebra.trace (ZMod 3) K (a*x))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    rw [mul_add,map_add,AddChar.map_add_eq_mul]

omit [CharP K 3] in
theorem trChar_injective : Function.Injective (trChar (K := K)) := by
  intro a b he
  have h := (traceForm_nondegenerate (ZMod 3) K).1 (a-b)
  simp_rw [Algebra.traceForm_apply] at h
  apply sub_eq_zero.mp
  apply h
  intro x
  rw [sub_mul,map_sub,sub_eq_zero]
  apply ZMod.injective_stdAddChar
  exact DFunLike.congr_fun he x

omit [CharP K 3] in
theorem trChar_exists (ψ : AddChar K ℂ) : ∃ a, trChar a = ψ :=
  ((Fintype.bijective_iff_injective_and_card trChar).mpr
    ⟨trChar_injective,(AddChar.card_eq (α := K)).symm⟩).2 ψ

theorem trace_sum (a b : K) (ha : a ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : K), ZMod.stdAddChar
      (Algebra.trace (ZMod 3) K (a/x^2+b*x))‖ ≤ 301*Real.sqrt (Fintype.card K) := by
  let ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
  let S := univ.erase (0:K)
  let f (x : K) := Algebra.trace (ZMod 3) K (a/x^2+b*x)
  let q := Fintype.card K
  let H : ℝ := (q:ℝ)/3+100*Real.sqrt q
  have hz : (∑ c, ψ c) = 0 := by
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro h
    have he : ψ 1 = ψ 0 := by rw [h]; rfl
    exact one_ne_zero (ZMod.injective_stdAddChar he)
  have hs : (∑ x ∈ S, ψ (f x)) = ∑ c, ((level a b c).card:ℂ)*ψ c := by
    rw [← sum_fiberwise' S f ψ]
    simp only [sum_const,nsmul_eq_mul]
    rfl
  have hc : (∑ c, ((level a b c).card:ℝ)) = (q:ℝ)-1 := by
    have h := sum_fiberwise' S f (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at h
    change (∑ c, (level a b c).card) = S.card at h
    have he : S.card = q-1 := by
      rw [show S = univ.erase (0:K) from rfl,card_erase_of_mem (mem_univ _),card_univ]
    rw [← Nat.cast_sum,h,he,Nat.cast_sub (show 1 ≤ q from Fintype.card_pos),Nat.cast_one]
  change ‖∑ x ∈ S, ψ (f x)‖ ≤ 301*Real.sqrt q
  rw [hs]
  have he : (∑ c, ((level a b c).card:ℂ)*ψ c) =
      -∑ c, ((H - ((level a b c).card:ℝ):ℝ):ℂ)*ψ c := by
    simp only [Complex.ofReal_sub,Complex.ofReal_natCast,sub_mul,sum_sub_distrib,← mul_sum,hz,
      mul_zero,zero_sub,neg_neg]
  rw [he,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hpt (c : ZMod 3) :
      ‖((H - ((level a b c).card:ℝ):ℝ):ℂ)*ψ c‖ = H - ((level a b c).card:ℝ) := by
    rw [norm_mul,ψ.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (level_upper a b c ha))]
  simp_rw [hpt]
  rw [sum_sub_distrib,hc,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (Fintype.card_pos (α := K))
  have hl : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq
  unfold H
  norm_num
  linarith

theorem inverse_square_aux (ψ χ : AddChar K ℂ) (hψ : ψ ≠ 1) (a : K) (ha : a ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : K), ψ (a/x^2) * χ x‖ ≤ 301*Real.sqrt (Fintype.card K) := by
  obtain ⟨u,rfl⟩ := trChar_exists ψ
  obtain ⟨b,rfl⟩ := trChar_exists χ
  have hu : u ≠ 0 := by
    intro h
    apply hψ
    ext x
    simp [h,trChar]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (trace_sum (u*a) b (mul_ne_zero hu ha))
  intro x _
  change ZMod.stdAddChar (Algebra.trace (ZMod 3) K (u*(a/x^2))) *
    ZMod.stdAddChar (Algebra.trace (ZMod 3) K (b*x)) = _
  rw [← AddChar.map_add_eq_mul,← map_add,← mul_div_assoc]

end Chowla05.Inverse

namespace Chowla05.Inverse
open Finset
open scoped Classical

theorem inverse_square {K : Type} [Field K] [Fintype K] [CharP K 3] (ψ χ : AddChar K ℂ)
    (hψ : ψ ≠ 1) (a : K) (ha : a ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : K), ψ (a/x^2) * χ x‖ ≤ 301*Real.sqrt (Fintype.card K) := by
  let : Algebra (ZMod 3) K := ZMod.algebra _ _
  exact inverse_square_aux ψ χ hψ a ha

end Chowla05.Inverse
