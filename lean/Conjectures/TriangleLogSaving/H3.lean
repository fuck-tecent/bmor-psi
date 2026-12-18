import Mathlib

namespace RigidPair
open Finset Polynomial
noncomputable section

def word (N : ℕ) (a : ℕ → ℝ) : ℝ[X] := ∑ i ∈ Icc 1 N, C (a i) * X^i
def revW (N : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ := a (N+1-i)
def corr (N : ℕ) (a : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Icc 1 (N-k), a i*a (i+k)
def zval (q : ℝ) (U : Finset ℕ) (i : ℕ) : ℝ := if i ∈ U then q-1 else -1
def trip (L : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ L then a i else if i ≤ 2*L then a (i-L) else -a (i-2*L)

private lemma cwExpand (N : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    (word N a * word N (revW N a)).coeff n =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
        if n = i + (N+1-j) then a i * a j else 0 := by
  unfold word
  rw [Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_bij (fun j _ => N+1-j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj k hk he
    rw [mem_Icc] at hj hk
    omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨N+1-j, mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    rw [mem_Icc] at hj
    rw [mul_mul_mul_comm, ← map_mul, ← pow_add, coeff_C_mul_X_pow,
      show N+1-(N+1-j) = j by omega, revW]

private lemma cwDiag (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if j = i+k then a i*a j else 0) =
      corr N a k := by
  simp_rw [Finset.sum_ite_eq']
  unfold corr
  have he : (Icc 1 N).filter (fun i => i+k ∈ Icc 1 N) = Icc 1 (N-k) := by
    ext i
    simp only [mem_filter, mem_Icc]
    omega
  rw [← Finset.sum_filter, he]

private lemma cwMinus (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (word N a * word N (revW N a)).coeff (N+1-k) = corr N a k := by
  rw [cwExpand, ← cwDiag]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hi hj
  split_ifs <;> first | rfl | omega

private lemma cwPlus (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (word N a * word N (revW N a)).coeff (N+1+k) = corr N a k := by
  rw [cwExpand, Finset.sum_comm, ← cwDiag]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hi hj
  rw [mul_comm (a j) (a i)]
  split_ifs <;> first | rfl | omega

lemma corr_iff (N : ℕ) (a b : ℕ → ℝ) :
    (∀ k < N, corr N a k = corr N b k) ↔
      word N a * word N (revW N a) = word N b * word N (revW N b) := by
  constructor
  · intro hc
    have hall (k : ℕ) : corr N a k = corr N b k := by
      by_cases hk : k < N
      · exact hc k hk
      · simp only [corr, Icc_eq_empty_of_lt (by omega : N-k < 1), Finset.sum_empty]
    apply Polynomial.ext
    intro n
    rcases le_total n (N+1) with hn | hn
    · have hz := (cwMinus N a (N+1-n)).trans ((hall _).trans (cwMinus N b (N+1-n)).symm)
      rwa [show N+1-(N+1-n) = n by omega] at hz
    · have hz := (cwPlus N a (n-(N+1))).trans ((hall _).trans (cwPlus N b (n-(N+1))).symm)
      rwa [show N+1+(n-(N+1)) = n by omega] at hz
  · intro hw k _
    rw [← cwMinus N a k, ← cwMinus N b k, hw]


private def eMark (U : Finset ℕ) (j : ℕ) : ℤ := if j ∈ U then 1 else 0
private def eBit (U : Finset ℕ) (j : ℕ) : ℝ := eMark U j
private def eHits (N : ℕ) (U : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ j ∈ Icc 1 (N-k), eMark U j * eMark U (j+k)
private def eMass (N : ℕ) (U : Finset ℕ) (k : ℕ) : ℝ :=
  (∑ j ∈ Icc 1 (N-k), eBit U j) + ∑ j ∈ Icc (k+1) N, eBit U j

private lemma eZ (q : ℝ) (U : Finset ℕ) (j : ℕ) :
    zval q U j = q * eBit U j - 1 := by
  by_cases h : j ∈ U <;> simp [zval,eBit,eMark,h]

private lemma eExpand (N : ℕ) (q : ℝ) (U : Finset ℕ) (k : ℕ) :
    corr N (zval q U) k =
      (∑ _j ∈ Icc 1 (N-k), (1:ℝ)) + q^2 * (eHits N U k:ℝ) - q * eMass N U k := by
  have sh : (∑ j ∈ Icc 1 (N-k), eBit U (j+k)) =
      ∑ j ∈ Icc (k+1) N, eBit U j := by
    apply sum_bij (fun j _ => j+k)
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro j _ l _ e
      omega
    · intro l hl
      rw [mem_Icc] at hl
      exact ⟨l-k,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro j _
      rfl
  unfold eMass
  rw [← sh]
  simp only [corr,eHits,Int.cast_sum,Int.cast_mul,← sum_add_distrib,mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [eZ,eZ]
  unfold eBit
  ring

private lemma eDrop (N : ℕ) (U : Finset ℕ) (k : ℕ) (hk : k < N) :
    eMass N U k = eMass N U (k+1) + (eBit U (k+1) + eBit U (N-k)) := by
  have h1 : Icc 1 (N-k) = insert (N-k) (Icc 1 (N-(k+1))) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  have h2 : Icc (k+1) N = insert (k+1) (Icc (k+1+1) N) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  have h1n : N-k ∉ Icc 1 (N-(k+1)) := by simp only [mem_Icc]; omega
  have h2n : k+1 ∉ Icc (k+1+1) N := by simp only [mem_Icc]; omega
  unfold eMass
  rw [h1,h2,sum_insert h1n,sum_insert h2n]
  ring

lemma ends (N : ℕ) (q : ℝ) (U V : Finset ℕ) (hq : 2 < q)
    (hc : ∀ k < N, corr N (zval q U) k = corr N (zval q V) k)
    (i : ℕ) (hi : i ∈ Icc 1 N) :
    zval q U i + zval q U (N+1-i) = zval q V i + zval q V (N+1-i) := by
  have qp : 0 < q := by linarith
  have eq (k : ℕ) (hk : k ≤ N) :
      q * ((eHits N U k:ℝ) - (eHits N V k:ℝ)) = eMass N U k - eMass N V k := by
    have h : corr N (zval q U) k = corr N (zval q V) k := by
      rcases hk.eq_or_lt with rfl|h
      · simp [corr]
      · exact hc k h
    rw [eExpand,eExpand] at h
    apply mul_left_cancel₀ qp.ne'
    linarith only [h]
  obtain ⟨hi1,hin⟩ := mem_Icc.mp hi
  let k := i-1
  have hk : k < N := by unfold k; omega
  let m : ℤ := (eHits N U k - eHits N V k) -
    (eHits N U (k+1) - eHits N V (k+1))
  have gap : q*(m:ℝ) = (eBit U (k+1) + eBit U (N-k)) -
      (eBit V (k+1) + eBit V (N-k)) := by
    simp only [m,Int.cast_sub]
    rw [mul_sub,eq k hk.le,eq (k+1) hk,eDrop N U k hk,eDrop N V k hk]
    ring
  have bits (W : Finset ℕ) (j : ℕ) : 0 ≤ eBit W j ∧ eBit W j ≤ 1 := by
    by_cases h : j ∈ W <;> simp [eBit,eMark,h]
  have bd : |q*(m:ℝ)| ≤ 2 := by
    rw [gap,abs_le]
    obtain ⟨a,b⟩ := bits U (k+1)
    obtain ⟨c,d⟩ := bits U (N-k)
    obtain ⟨e,f⟩ := bits V (k+1)
    obtain ⟨g,h⟩ := bits V (N-k)
    constructor <;> linarith only [a,b,c,d,e,f,g,h]
  have mz : m = 0 := by
    by_contra hm
    have hp : (0:ℤ) < |m| := abs_pos.mpr hm
    have hu : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by omega)
    rw [abs_mul,abs_of_pos qp] at bd
    linarith only [bd,hq,mul_le_mul_of_nonneg_left hu qp.le]
  rw [mz,Int.cast_zero,mul_zero,show k+1 = i by unfold k; omega,
    show N-k = N+1-i by unfold k; omega] at gap
  simp only [eZ]
  linarith only [congrArg (fun t : ℝ => q*t) gap]



private lemma threeBlocks (L : ℕ) (f : ℕ → ℝ[X]) :
    (∑ i ∈ Icc 1 (3*L), f i) = ∑ i ∈ Icc 1 L, (f i + f (L+i) + f (2*L+i)) := by
  have hs (n : ℕ) : Icc 1 n = Ico 1 (n+1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hs (3*L), hs L, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Nat.add_sub_cancel, show 3*L = L+L+L by omega,
    sum_range_add _ (L+L) L, sum_range_add _ L L, ← sum_add_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [show 1+(L+i) = L+(1+i) by omega, show 1+(L+L+i) = 2*L+(1+i) by omega]

lemma trip_word (L : ℕ) (a : ℕ → ℝ) :
    word (3*L) (trip L a) = word L a * (1 + X^L - X^(2*L)) := by
  unfold word
  rw [threeBlocks, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨hi1,hiL⟩ := mem_Icc.mp hi
  have h0 : trip L a i = a i := if_pos hiL
  have h1 : trip L a (L+i) = a i := by
    rw [trip, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have h2 : trip L a (2*L+i) = -a i := by
    rw [trip, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  rw [h0, h1, h2, map_neg, pow_add, pow_add]
  ring

private lemma tripRevWord (L : ℕ) (a : ℕ → ℝ) :
    word (3*L) (revW (3*L) (trip L a)) =
      word L (revW L a) * (-1 + X^L + X^(2*L)) := by
  unfold word
  rw [threeBlocks, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨hi1,hiL⟩ := mem_Icc.mp hi
  have h0 : revW (3*L) (trip L a) i = -revW L a i := by
    unfold revW trip
    rw [if_neg (by omega), if_neg (by omega), show 3*L+1-i-2*L = L+1-i by omega]
  have h1 : revW (3*L) (trip L a) (L+i) = revW L a i := by
    unfold revW trip
    rw [if_neg (by omega), if_pos (by omega), show 3*L+1-(L+i)-L = L+1-i by omega]
  have h2 : revW (3*L) (trip L a) (2*L+i) = revW L a i := by
    unfold revW trip
    rw [if_pos (by omega), show 3*L+1-(2*L+i) = L+1-i by omega]
  rw [h0, h1, h2, map_neg, pow_add, pow_add]
  ring

lemma sameProduct (L : ℕ) (a : ℕ → ℝ) :
    word (3*L) (trip L a) * word (3*L) (revW (3*L) (trip L a)) =
      word (3*L) (trip L (revW L a)) * word (3*L) (revW (3*L) (trip L (revW L a))) := by
  have he : word L (revW L (revW L a)) = word L a := by
    unfold word
    refine Finset.sum_congr rfl ?_
    intro i hi
    have := (mem_Icc.mp hi).2
    unfold revW
    rw [show L+1-(L+1-i) = i by omega]
  rw [trip_word, tripRevWord, trip_word, tripRevWord, he]
  ring



lemma wCoeff (N : ℕ) (a : ℕ → ℝ) (i : ℕ) (hi : i ∈ Icc 1 N) :
    (word N a).coeff i = a i := by
  simp only [word, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, if_pos hi]

lemma wEq (N : ℕ) {a b : ℕ → ℝ} (h : ∀ i ∈ Icc 1 N, a i = b i) :
    word N a = word N b := by
  unfold word
  exact sum_congr rfl fun i hi => by rw [h i hi]

lemma wRevEq (N : ℕ) {a b : ℕ → ℝ} (h : ∀ i ∈ Icc 1 N, a i = b i) :
    word N (revW N a) = word N (revW N b) := by
  apply wEq
  intro i hi
  apply h
  simp only [mem_Icc] at hi ⊢
  omega

lemma recover (N : ℕ) {a b : ℕ → ℝ} (h : word N a = word N b) :
    ∀ i ∈ Icc 1 N, a i = b i := by
  intro i hi
  rw [← wCoeff N a i hi, ← wCoeff N b i hi, h]

lemma splitChoice (A B D E : ℝ[X]) (hs : A+B = D+E) (hp : A*B = D*E) :
    A = D ∨ A = E := by
  have hz : (A-D)*(A-E) = 0 := by
    linear_combination A * hs - hp
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

lemma rigid (N : ℕ) (q : ℝ) (U V : Finset ℕ) (hq : 2 < q)
    (hc : ∀ k < N, corr N (zval q U) k = corr N (zval q V) k) :
    (∀ i ∈ Icc 1 N, zval q U i = zval q V i) ∨
    (∀ i ∈ Icc 1 N, zval q U i = zval q V (N+1-i)) := by
  have hp := (corr_iff N _ _).mp hc
  have hs : word N (zval q U) + word N (revW N (zval q U)) =
      word N (zval q V) + word N (revW N (zval q V)) := by
    unfold word
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← add_mul, ← add_mul, ← map_add, ← map_add]
    unfold revW
    rw [ends N q U V hq hc i hi]
  rcases splitChoice _ _ _ _ hs hp with h | h
  · exact Or.inl (recover N h)
  · exact Or.inr (recover N h)

lemma zsum (L : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 L) :
    (∑ i ∈ Icc 1 L, zval 2 S i) = 2 * (S.card : ℝ) - L := by
  have eq (i : ℕ) : zval 2 S i = (if i ∈ S then (2:ℝ) else 0) - 1 := by
    by_cases h : i ∈ S <;> simp [zval, h]
  have h : (Icc 1 L).filter (fun i => i ∈ S) = S := by
    ext i
    simp only [mem_filter, and_iff_right_of_imp (show i ∈ S → i ∈ Icc 1 L from fun h => hS h)]
  simp_rw [eq]
  rw [sum_sub_distrib, ← sum_filter, h, sum_const, sum_const, Nat.card_Icc]
  simp [mul_comm]

lemma zrep (N : ℕ) (a : ℕ → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hs : (∑ i ∈ Icc 1 N, a i) = 0) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 N ∧ 2*U.card = N ∧ ∀ i ∈ Icc 1 N, zval 2 U i = a i := by
  let U := (Icc 1 N).filter (fun i => a i = 1)
  have hU : U ⊆ Icc 1 N := filter_subset _ _
  have hz : ∀ i ∈ Icc 1 N, zval 2 U i = a i := by
    intro i hi
    rcases ha i with h | h <;> norm_num [zval, U, hi, h]
  refine ⟨U,hU,?_,hz⟩
  have h : (∑ i ∈ Icc 1 N, zval 2 U i) = 0 := (sum_congr rfl hz).trans hs
  rw [zsum N U hU, sub_eq_zero] at h
  exact_mod_cast h

lemma balance (L : ℕ) (a : ℕ → ℝ) (ha : (∑ i ∈ Icc 1 L, a i) = 0) :
    (∑ i ∈ Icc 1 (3*L), trip L a i) = 0 := by
  have h := congrArg (Polynomial.eval (1:ℝ)) (trip_word L a)
  simpa [word, eval_finsetSum, ha] using h

lemma balanceRev (L : ℕ) (a : ℕ → ℝ) (ha : (∑ i ∈ Icc 1 L, a i) = 0) :
    (∑ i ∈ Icc 1 L, revW L a i) = 0 := by
  refine Eq.trans ?_ ha
  apply sum_bij' (fun i _ => L+1-i) (fun i _ => L+1-i) <;>
    intros <;> simp only [revW, mem_Icc] at * <;> first | rfl | omega

lemma signs (L : ℕ) (a : ℕ → ℝ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    ∀ i, trip L a i = 1 ∨ trip L a i = -1 := by
  intro i
  unfold trip
  split
  · exact ha _
  split
  · exact ha _
  rcases ha (i-2*L) with e | e <;> simp [e]


lemma seed (m : ℕ) (hm : 4 ≤ m) :
    ∃ a : ℕ → ℝ, (∀ i, a i = 1 ∨ a i = -1) ∧ (∑ i ∈ Icc 1 (2*m), a i) = 0 ∧
      a 1 = 1 ∧ a (2*m) = -1 ∧ a m = -1 ∧ a (m+1) = -1 := by
  let S := insert (m+2) (Icc 1 (m-1))
  have hs : S ⊆ Icc 1 (2*m) := by
    intro i hi
    simp only [S,mem_insert,mem_Icc] at hi ⊢
    omega
  have hsize : S.card = m := by
    have h : m+2 ∉ Icc 1 (m-1) := by simp only [mem_Icc]; omega
    unfold S
    rw [card_insert_of_notMem h, Nat.card_Icc]
    omega
  refine ⟨zval 2 S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold zval
    split <;> norm_num
  · rw [zsum _ _ hs, hsize]
    push_cast
    ring
  · rw [zval, if_pos (by simp only [S,mem_insert,mem_Icc]; omega)]
    norm_num
  all_goals rw [zval, if_neg (by simp only [S,mem_insert,mem_Icc]; omega)]

lemma witnesses (m : ℕ) (hm : 4 ≤ m) (a : ℕ → ℝ) (h1 : a 1 = 1)
    (hl : a (2*m) = -1) (hm₁ : a m = -1) (hm₂ : a (m+1) = -1)
    (u v : ℕ → ℝ)
    (hu : ∀ i ∈ Icc 1 (3*(2*m)), u i = trip (2*m) a i)
    (hv : ∀ i ∈ Icc 1 (3*(2*m)), v i = trip (2*m) (revW (2*m) a) i) :
    ¬ ((∀ i ∈ Icc 1 (3*(2*m)), u i = v i) ∨
       (∀ i ∈ Icc 1 (3*(2*m)), u i = v (3*(2*m)+1-i))) ∧
    ¬ ((∀ i ∈ Icc 1 (3*(2*m)), u i = -v i) ∨
       (∀ i ∈ Icc 1 (3*(2*m)), u i = -v (3*(2*m)+1-i))) := by
  have hu₁ : u 1 = 1 := by
    rw [hu _ (by simp only [mem_Icc]; omega), trip, if_pos (by omega), h1]
  have hv₁ : v 1 = -1 := by
    rw [hv _ (by simp only [mem_Icc]; omega), trip, if_pos (by omega), revW,
      Nat.add_sub_cancel, hl]
  have hv₂ : v (3*(2*m)+1-1) = -1 := by
    rw [hv _ (by simp only [mem_Icc]; omega), trip, if_neg (by omega), if_neg (by omega), revW,
      show 2*m+1-(3*(2*m)+1-1-2*(2*m)) = 1 by omega, h1]
  have hu₃ : u m = -1 := by
    rw [hu _ (by simp only [mem_Icc]; omega), trip, if_pos (by omega), hm₁]
  have hv₃ : v m = -1 := by
    rw [hv _ (by simp only [mem_Icc]; omega), trip, if_pos (by omega), revW,
      show 2*m+1-m = m+1 by omega, hm₂]
  have hu₄ : u (2*m+1) = 1 := by
    rw [hu _ (by simp only [mem_Icc]; omega), trip, if_neg (by omega), if_pos (by omega),
      show 2*m+1-2*m = 1 by omega, h1]
  have hv₄ : v (3*(2*m)+1-(2*m+1)) = 1 := by
    rw [hv _ (by simp only [mem_Icc]; omega), trip, if_neg (by omega), if_pos (by omega), revW,
      show 2*m+1-(3*(2*m)+1-(2*m+1)-2*m) = 1 by omega, h1]
  constructor
  · rintro (e | e)
    · linarith only [e 1 (by simp only [mem_Icc]; omega), hu₁, hv₁]
    · linarith only [e 1 (by simp only [mem_Icc]; omega), hu₁, hv₂]
  · rintro (e | e)
    · linarith only [e m (by simp only [mem_Icc]; omega), hu₃, hv₃]
    · linarith only [e (2*m+1) (by simp only [mem_Icc]; omega), hu₄, hv₄]

end
end RigidPair

open RigidPair



theorem Conjectures.TriangleLogSaving.H3 : (open scoped Classical in
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let z := fun (q : ℝ) (U : Finset ℕ) (i : ℕ) => if i ∈ U then q-1 else -1
let pair := fun (q : ℝ) (N : ℕ) (U V : Finset ℕ) =>
  U ⊆ Finset.Icc 1 N ∧ V ⊆ Finset.Icc 1 N ∧ ∀ k < N, C (z q U) N k = C (z q V) N k
let same := fun (a d : ℕ → ℝ) (N : ℕ) =>
  (∀ i ∈ Finset.Icc 1 N, a i = d i) ∨ (∀ i ∈ Finset.Icc 1 N, a i = d (N+1-i))
(∀ (q : ℝ) (N : ℕ) (U V : Finset ℕ), 2 < q → 1 ≤ N → pair q N U V →
  same (z q U) (z q V) N) ∧
(∀ X : ℕ, ∃ (N : ℕ) (U V : Finset ℕ), X ≤ N ∧ 2 ≤ N ∧
  2*U.card = N ∧ 2*V.card = N ∧ pair 2 N U V ∧
  ¬ same (z 2 U) (z 2 V) N ∧ ¬ same (z 2 U) (fun i => -z 2 V i) N)) := by
  dsimp only
  constructor
  · intro q N U V hq _ h
    exact rigid N q U V hq h.2.2
  · intro X
    let m := X+4
    have hm : 4 ≤ m := by omega
    let L := 2*m
    let N := 3*L
    obtain ⟨a,ha,hz,h1,hl,hm₁,hm₂⟩ := seed m hm
    obtain ⟨U,hU,cu,hu⟩ := zrep N (trip L a) (signs L a ha) (balance L a hz)
    obtain ⟨V,hV,cv,hv⟩ := zrep N (trip L (revW L a))
      (signs L _ (fun i => ha _)) (balance L _ (balanceRev L a hz))
    refine ⟨N,U,V,by omega, by omega,cu,cv,⟨hU,hV,?_⟩,
      witnesses m hm a h1 hl hm₁ hm₂ _ _ hu hv⟩
    apply (corr_iff N (zval 2 U) (zval 2 V)).mpr
    rw [wEq N hu, wRevEq N hu, wEq N hv, wRevEq N hv]
    exact sameProduct L a
