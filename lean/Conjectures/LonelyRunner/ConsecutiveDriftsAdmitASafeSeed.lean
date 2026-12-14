import Mathlib

namespace RunnerShiftLocal

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

private theorem near (x r : K) :
    min (Int.fract x) (1 - Int.fract x) ≤ r ↔
      ∃ z : ℤ, |x - z| ≤ r := by
  constructor
  · intro h
    rcases min_le_iff.mp h with h | h
    · exact ⟨⌊x⌋, by rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]; exact h⟩
    · refine ⟨⌊x⌋+1, ?_⟩
      rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one x))]
      unfold Int.fract at h
      linarith
  · rintro ⟨z, hz⟩
    rcases abs_le.mp hz with ⟨h₁,h₂⟩
    rcases le_or_gt z ⌊x⌋ with h|h
    · apply min_le_of_left_le
      have h' : (z : K) ≤ ⌊x⌋ := by exact_mod_cast h
      unfold Int.fract
      linarith
    · apply min_le_of_right_le
      have h' : (⌊x⌋ : K) + 1 ≤ z := by exact_mod_cast (show ⌊x⌋ + 1 ≤ z by omega)
      unfold Int.fract
      linarith

private theorem grid {p v w a b : ℕ} {e l : ℤ} (hp : p.Prime) (hw : ¬ p ∣ w)
    (hv : (a : ℤ) * v - e * b * w = (p : ℤ) * l) (j : ℤ) :
    ∃ x : Fin p, ∃ y z : ℤ,
      (w : ℤ)*x.val - (a : ℤ)*j = (p : ℤ)*y ∧
      (v : ℤ)*x.val - e*b*j = (p : ℤ)*z := by
  have hc := Nat.gcd_eq_gcd_ab w p
  rw [(hp.coprime_iff_not_dvd.mpr hw).symm.gcd_eq_one, Nat.cast_one] at hc
  let H := w.gcdA p * j
  let d := ((a : ℤ) * H) / p
  have pp : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  let x : Fin p := ⟨((a : ℤ) * H % p).toNat, by
    have := Int.emod_lt_of_pos ((a : ℤ)*H) pp
    omega⟩
  have hx : (x.val : ℤ) = (a : ℤ)*H - p*d := by
    dsimp [x,d]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne')]
    linear_combination Int.emod_add_mul_ediv ((a : ℤ)*H) p
  refine ⟨x, -((a : ℤ)*w.gcdB p*j) - w*d, l*H - e*b*w.gcdB p*j - v*d, ?_, ?_⟩
  · rw [hx]
    unfold H
    linear_combination - (a : ℤ)*j * hc
  · rw [hx]
    unfold H
    linear_combination (w.gcdA p*j) * hv - (e*b*j) * hc

private theorem interval {N p a : ℕ} (hn : 0 < N) (hp : 0 < p) (ha : 0 < a)
    (z : K) :
    ∃ J : ℤ, ∀ i : ℕ, i < 2*p/(N*a) →
      |((a : K) * ((J : K) + i) + z) / p| ≤ 1/(N : K) := by
  let c := (-(p:K)/N-z)/a
  refine ⟨⌈c⌉, ?_⟩
  intro i hi
  have pa : 0 < (a : K) := by positivity
  have pn : 0 < (N : K) := by positivity
  have pp : 0 < (p : K) := by positivity
  have hc : c * a = -(p:K)/N-z := div_mul_cancel₀ _ pa.ne'
  have low := mul_le_mul_of_nonneg_right (Int.le_ceil c) pa.le
  have up := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one c) pa
  have ih : (i+1)*(N*a) ≤ 2*p :=
    (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
  have ih' : ((i : K)+1)*((N : K)*a) ≤ 2*p := by exact_mod_cast ih
  have ih'' : ((i : K)+1)*a ≤ 2*p/(N:K) := by
    apply (le_div_iff₀ pn).mpr
    linarith
  rw [neg_div] at hc
  rw [mul_div_assoc] at ih''
  have he : 1 / (N:K) * p = (p:K)/N := by ring
  rw [abs_le, le_div_iff₀ pp, div_le_iff₀ pp]
  constructor
  · rw [neg_mul, he]
    have hia : 0 ≤ (i : K)*a := by positivity
    linarith
  · rw [he]
    linarith

private theorem center {a b : ℕ} {e : ℤ} (hab : a.Coprime b)
    (he : e = 1 ∨ e = -1) (z : ℤ) : ∃ r t : ℤ, (a : ℤ)*r - e*b*t = z := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  refine ⟨a.gcdA b*z, -e*a.gcdB b*z, ?_⟩
  rcases he with rfl|rfl <;> linear_combination -z * h

private theorem uniqueIndex {N p a w : ℕ} (hn : 20 ≤ N) (hp : p.Prime)
    (ha : 0 < a) (hap : a < p) (J : ℤ)
    (x : ℕ → Fin p) (y : ℕ → ℤ)
    (hy : ∀ i, (w : ℤ)*(x i).val - (a : ℤ)*(J+i) = (p : ℤ)* y i) :
    Set.InjOn x (↑(Finset.range (2*p/(N*a))) : Set ℕ) := by
  intro i hi j hj hij
  have h := hy i
  rw [hij] at h
  have heq : (a : ℤ)*j - (a : ℤ)*i = (p : ℤ)*(y i - y j) := by
    linear_combination h - hy j
  have hm : a*i ≡ a*j [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    push_cast
    exact ⟨_, heq⟩
  have hpa := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)
  have hbound : 2*p/(N*a) ≤ p := by
    have hn' : 2 ≤ N*a := by nlinarith
    have hle := Nat.div_mul_le_self (2*p) (N*a)
    exact Nat.le_of_mul_le_mul_right (hle.trans (by nlinarith : 2*p ≤ p*(N*a))) (by omega)
  exact (Nat.ModEq.cancel_left_of_coprime hpa.gcd_eq_one hm).eq_of_lt_of_lt
    ((Finset.mem_range.mp hi).trans_le hbound) ((Finset.mem_range.mp hj).trans_le hbound)

end RunnerShiftLocal

open RunnerShiftLocal in
private theorem earlierShift {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] : (by
  classical
  exact
    let ρ : K → K := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ N p : ℕ, 20 ≤ N → p.Prime → N ^ 2 < p →
    ∀ s : K,
    let rel := fun (v w a b : ℕ) =>
      0 < b ∧ b ≤ a ∧ a < p ∧ Nat.Coprime a b ∧
      ∃ ε l : ℤ, (ε = 1 ∨ ε = -1) ∧
        (a : ℤ) * v - ε * b * w = (p : ℤ) * l ∧
        ρ ((l : K) * s) ≤ ((a : K) - b) / N
    let bad := fun (v : ℕ) (x : Fin p) =>
      ρ ((v : K) * ((x.val : K) + s) / p) ≤ 1 / (N : K)
    ∀ v w a b : ℕ, ¬ p ∣ v → ¬ p ∣ w → rel v w a b →
      2 * p / (N * a) ≤ (Finset.univ.filter (fun x => bad v x ∧ bad w x)).card) := by
  classical
  intro ρ N p hn hp _ s rel bad v w a b _ hw h
  rcases h with ⟨hb,hba,hap,hab,e,l,he,hl,hr⟩
  have ha : 0 < a := hb.trans_le hba
  have hn' : 0 < N := by omega
  obtain ⟨z,hz⟩ := (near _ _).mp hr
  obtain ⟨r,t,ht⟩ := center hab he z
  obtain ⟨J,hJ⟩ := interval hn' hp.pos ha ((w:K)*s - p*(t:K))
  choose x y q hx hq using fun i : ℕ => grid hp hw hl (J+i)
  rw [← Finset.card_range (2*p/(N*a))]
  apply Finset.card_le_card_of_injOn x _ (uniqueIndex hn hp ha hap J x y hx)
  intro i hi
  have hA : 0 < (a : K) := by positivity
  have hP : 0 < (p : K) := by exact_mod_cast hp.pos
  have hN : 0 < (N : K) := by positivity
  have hW : (w:K)*(x i).val - (a:K)*((J:K)+i) = (p:K)*(y i) := by
    exact_mod_cast hx i
  have hV : (v:K)*(x i).val - (e:K)*b*((J:K)+i) = (p:K)*(q i) := by
    exact_mod_cast hq i
  have hL : (a:K)*v - (e:K)*b*w = (p:K)*l := by exact_mod_cast hl
  have hT : (a:K)*r - (e:K)*b*t = z := by exact_mod_cast ht
  let d := ((a:K)*((J:K)+i) + ((w:K)*s-p*(t:K)))/p
  have hd : |d| ≤ 1/(N:K) := hJ i (Finset.mem_range.mp hi)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · apply (near _ _).mpr
    refine ⟨q i+r, ?_⟩
    have key : (a:K)*((v:K)*((x i).val+s)/p - ((q i+r : ℤ):K)) =
        (e:K)*b*d + ((l:K)*s-z) := by
      rw [Int.cast_add]
      unfold d
      field_simp
      linear_combination (a:K) * hV + s * hL - (p:K) * hT
    apply (mul_le_mul_iff_right₀ hA).mp
    rw [← abs_of_pos hA, ← abs_mul, key, abs_of_pos hA]
    refine (abs_add_le _ _).trans ?_
    have ae : |(e:K)| = 1 := by rcases he with rfl|rfl <;> simp
    rw [abs_mul, abs_mul, ae, one_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg b)) hz).trans ?_
    exact le_of_eq (by ring)
  · apply (near _ _).mpr
    refine ⟨y i+t, ?_⟩
    have key : (w:K)*((x i).val+s)/p - ((y i+t : ℤ):K) = d := by
      rw [Int.cast_add]
      unfold d
      field_simp
      linear_combination hW
    rw [key]
    exact hd

namespace RunnerShiftLocal

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

private theorem badCap {N p v : ℕ} (hn : 0 < N) (hp : p.Prime) (hv : ¬ p ∣ v)
    (s : K) (B : Finset (Fin p))
    (h : ∀ x ∈ B, ∃ z : ℤ, |(v:K)*((x.val:K)+s)/p-z| ≤ 1/(N:K)) :
    B.card ≤ 2*p/N+1 := by
  classical
  let b := -(p:K)/N - (v:K)*s
  let J : ℤ := ⌈b⌉
  have pn : 0 < (N : K) := by positivity
  have pp : 0 < (p : K) := by exact_mod_cast hp.pos
  have hx : ∀ x : Fin p, ∃ z : ℤ, x ∈ B →
      |(v:K)*((x.val:K)+s)/p-z| ≤ 1/(N:K) := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨z,hz⟩ := h x hx
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose z hz using hx
  let k := fun x : Fin p => (v:ℤ)*x.val - (p:ℤ)*z x
  have bounds (x : Fin p) (hx : x ∈ B) :
      J ≤ k x ∧ ((k x:K)-J) ≤ 2*p/(N:K) := by
    have h₁ := (abs_le.mp (hz x hx))
    have h₂ := (le_div_iff₀ pp).mp (show -(1/(N:K)) + z x ≤ (v:K)*((x.val:K)+s)/p by linarith)
    have h₃ := (div_le_iff₀ pp).mp (show (v:K)*((x.val:K)+s)/p ≤ 1/(N:K) + z x by linarith)
    have eq : (1/(N:K)) * p = (p:K)/N := by ring
    have lower : b ≤ (k x:K) := by
      dsimp [k,b]
      push_cast
      rw [add_mul, neg_mul, eq] at h₂
      rw [neg_div]
      linarith
    refine ⟨Int.ceil_le.mpr lower, ?_⟩
    have hj : b ≤ (J:K) := Int.le_ceil _
    dsimp [b] at hj
    rw [neg_div] at hj
    rw [add_mul, eq] at h₃
    dsimp [k]
    push_cast
    rw [mul_div_assoc]
    linarith
  rw [← Finset.card_range (2*p/N+1)]
  apply Finset.card_le_card_of_injOn (fun x => (k x-J).toNat)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := bounds x hx
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hn).mpr
    have hu : (((k x-J).toNat:ℕ):K) = (k x:K)-J := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h₁), Int.cast_sub]
    rw [← hu] at h₂
    exact_mod_cast (le_div_iff₀ pn).mp h₂
  · intro x hx y hy he
    have h₁ := (bounds x hx).1
    have h₂ := (bounds y hy).1
    change (k x-J).toNat = (k y-J).toNat at he
    have eq : k x = k y := by omega
    have hm : v*x.val ≡ v*y.val [MOD p] := by
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd]
      push_cast
      refine ⟨z y-z x, ?_⟩
      dsimp [k] at eq
      linear_combination -eq
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_iff_not_dvd.mpr hv).gcd_eq_one hm).eq_of_lt_of_lt x.isLt y.isLt)

private theorem chooseOutside {p m cap : ℕ} (B : Fin m → Finset (Fin p))
    (E : Finset (Fin m)) (cost : Fin m → ℕ)
    (hb : ∀ i, (B i).card ≤ cap)
    (hh : ∀ i ∈ E, ∃ j, j < i ∧ cost i ≤ (B j ∩ B i).card)
    (hsize : m * cap < p + ∑ i ∈ E, cost i) :
    ∃ x : Fin p, ∀ i, x ∉ B i := by
  classical
  let D := fun i => (B i).filter fun x => ∀ j, j < i → x ∉ B j
  have hd : ∀ i, (D i).card + (if i ∈ E then cost i else 0) ≤ cap := by
    intro i
    have hs : D i ⊆ B i := Finset.filter_subset _ _
    by_cases hi : i ∈ E
    · simp only [ite_eq_left hi]
      obtain ⟨j,hj,hc⟩ := hh i hi
      have hdis : Disjoint (D i) (B j ∩ B i) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hy
        exact (Finset.mem_filter.mp hx).2 j hj (Finset.mem_inter.mp hy).1
      refine (Nat.add_le_add_left hc _).trans ?_
      rw [← Finset.card_union_of_disjoint hdis]
      exact (Finset.card_le_card (Finset.union_subset hs Finset.inter_subset_right)).trans (hb i)
    · rw [ite_eq_right hi, Nat.add_zero]
      exact (Finset.card_le_card hs).trans (hb i)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ht
  have hlt : (Finset.univ.biUnion D).card < (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_biUnion_le (by omega)
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, ?_⟩
  intro i hi
  let S := Finset.univ.filter (fun j => x ∈ B j)
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  apply hx
  refine Finset.mem_biUnion.mpr ⟨S.min' hS, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
  · intro j hj h
    exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end RunnerShiftLocal

open RunnerShiftLocal in
private theorem priorForest {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] : (by
  classical
  exact
    let ρ : K → K := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ N p : ℕ, 20 ≤ N → p.Prime → N ^ 2 < p →
    let c := 2 * N / 5
    let m := N - 1 - c
    ∀ (s : K) (u : Fin c → ℕ) (v : Fin m → ℕ),
    0 < s → s < 1 → (∀ i, 1 / (N : K) < ρ ((u i : K) * s)) → (∀ i, ¬ p ∣ v i) →
    let rel := fun (v w a b : ℕ) =>
      0 < b ∧ b ≤ a ∧ a < p ∧ Nat.Coprime a b ∧
      ∃ ε l : ℤ, (ε = 1 ∨ ε = -1) ∧
        (a : ℤ) * v - ε * b * w = (p : ℤ) * l ∧
        ρ ((l : K) * s) ≤ ((a : K) - b) / N
    ∀ (E : Finset (Fin m)) (a b : Fin m → ℕ),
    (∀ i ∈ E, ∃ j : Fin m, j < i ∧ rel (v j) (v i) (a i) (b i)) →
    m * (2 * p / N + 1) < p + ∑ i ∈ E, 2 * p / (N * a i) →
    ∃ x : Fin p, let t := ((x.val : K) + s) / p
                 0 < t ∧ (∀ i, 1 / (N : K) < ρ ((p : K) * u i * t)) ∧
                 ∀ i, 1 / (N : K) < ρ ((v i : K) * t)) := by
  classical
  intro ρ N p hn hp hnp c m s u v hs _ hu hv rel E a b he hsize
  let bad := fun (i : Fin m) (x : Fin p) =>
    ρ ((v i:K)*((x.val:K)+s)/p) ≤ 1/(N:K)
  let B := fun i => Finset.univ.filter (bad i)
  have hb : ∀ i, (B i).card ≤ 2*p/N+1 := by
    intro i
    apply badCap (by omega : 0 < N) hp (hv i) s
    intro x hx
    exact (near _ _).mp (Finset.mem_filter.mp hx).2
  let cost := fun i => 2*p/(N*a i)
  have hh : ∀ i ∈ E, ∃ j, j < i ∧ cost i ≤ (B j ∩ B i).card := by
    intro i hi
    obtain ⟨j,hj,hrel⟩ := he i hi
    refine ⟨j,hj,?_⟩
    have h := earlierShift N p hn hp hnp s (v j) (v i) (a i) (b i) (hv j) (hv i) hrel
    refine h.trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx₁⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx₂⟩⟩
  obtain ⟨x,hx⟩ := chooseOutside B E cost hb hh hsize
  have hP : 0 < (p:K) := by exact_mod_cast hp.pos
  refine ⟨x, ?_⟩
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · intro i
    have eq : (p:K)*u i*(((x.val:K)+s)/p) = (u i:K)*s + ((u i*x.val:ℕ):K) := by
      push_cast
      field_simp
      ring
    rw [eq]
    unfold ρ
    rw [Int.fract_add_natCast]
    exact hu i
  · intro i
    rw [← mul_div_assoc]
    exact lt_of_not_ge fun h => hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

namespace RunnerShiftLocal

private theorem room {N p m c e : ℕ} (hn : 20 ≤ N) (hnp : N^2 < p)
    (hc : c = 2*N/5) (hm : m = N-1-c) (he : m ≤ c+e) :
    m*(2*p/N+1) < p + e*(2*p/(N*2)) := by
  let f := m-c
  have hf : f ≤ e := by unfold f; omega
  have h₁ : m+f ≤ N := by unfold f; omega
  have h₂ : 2*m+1 ≤ N + f := by unfold f; omega
  have h₃ : p ≤ (2*p/(N*2))*N + N := by
    have hd := Nat.mod_add_div (2*p) (N*2)
    have hl := Nat.mod_lt (2*p) (show 0<N*2 by omega)
    nlinarith
  have h₄ := Nat.mul_le_mul_left m (Nat.div_mul_le_self (2*p) N)
  have h₅ := Nat.mul_le_mul_left f h₃
  have h₆ := Nat.mul_le_mul_right p h₂
  have h₇ := Nat.mul_le_mul_right N h₁
  have h₈ := Nat.mul_le_mul_right N (Nat.mul_le_mul_right (2*p/(N*2)) hf)
  apply Nat.lt_of_mul_lt_mul_right (show m*(2*p/N+1)*N < (p + e*(2*p/(N*2)))*N from ?_)
  nlinarith only [hnp,h₄,h₅,h₆,h₇,h₈]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

private theorem locate {N D : ℕ} (hn : 20 ≤ N) (hd : 6*N ≤ D) :
    ∃ s : K, 1 / (N : K) < s ∧ s ≤ 7 / (6 * (N:K)) ∧
      ∃ z : ℤ, |(D:K)*s-z| ≤ 1/(N:K) ∧ |((D:K)+1)*s-z| ≤ 1/(N:K) := by
  let a : K := (D:K)+1/2
  let z : ℤ := ⌊a/N⌋ + 1
  have hN : 0 < (N:K) := by positivity
  have hd' : 6*(N:K) ≤ (D:K) := by exact_mod_cast hd
  have ha : 6*(N:K) ≤ a := by unfold a; linarith
  have pa : 0 < a := by linarith
  let s := (z:K)/a
  have hz : (z:K) = (⌊a/N⌋:K) + 1 := by simp [z]
  have hs : 1/(N:K) < s := by
    apply (lt_div_iff₀ pa).mpr
    rw [hz, show (1/(N:K))*a = a/N by ring]
    exact Int.lt_floor_add_one _
  have hs' : s ≤ 7/(6*(N:K)) := by
    apply (div_le_iff₀ pa).mpr
    rw [hz]
    refine (add_le_add_left (Int.floor_le (a/N)) 1).trans ?_
    field_simp
    linarith
  refine ⟨s,hs,hs',z,?_⟩
  have q : s ≤ 2/(N:K) := hs'.trans (by field_simp; norm_num)
  have pos : 0 < s := lt_trans (by positivity) hs
  have eq : s * ((D:K)+1/2) = z := div_mul_cancel₀ _ pa.ne'
  rw [show (2:K)/(N:K) = 2*(N:K)⁻¹ by ring] at q
  rw [one_div]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end RunnerShiftLocal

open RunnerShiftLocal in
theorem Conjectures.LonelyRunner.ConsecutiveDriftsAdmitASafeSeed : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ N p : ℕ, 20 ≤ N → p.Prime → N ^ 2 < p →
    let c := 2 * N / 5
    let m := N - 1 - c
    ∀ (D : ℕ) (u : Fin c → ℕ) (v : Fin m → ℕ), 6 * N ≤ D →
    (∀ i, 0 < u i ∧ 5 * u i ≤ 4 * N) → (∀ i, ¬ p ∣ v i) →
    (∃ E : Finset (Fin m), m ≤ c + E.card ∧
      ∀ i ∈ E, ∃ j : Fin m, j < i ∧
        (v i = 2 * v j + p * D ∨ v i = 2 * v j + p * (D + 1))) →
    ∃ s : ℝ, 1 / (N : ℝ) < s ∧ s ≤ 7 / (6 * (N : ℝ)) ∧
      ρ ((D : ℝ) * s) ≤ 1 / (N : ℝ) ∧ ρ (((D : ℝ) + 1) * s) ≤ 1 / (N : ℝ) ∧
      ∃ x : Fin p, let t := ((x.val : ℝ) + s) / p
                   0 < t ∧ (∀ i, 1 / (N : ℝ) < ρ ((p : ℝ) * u i * t)) ∧
                   ∀ i, 1 / (N : ℝ) < ρ ((v i : ℝ) * t)) := by
  classical
  intro ρ N p hn hp hnp c m D u v hD hu hv he
  obtain ⟨E,hE,hpairs⟩ := he
  obtain ⟨s,hs,hs',z,hz,hz'⟩ := locate (K := ℝ) hn hD
  have hn' : (20:ℝ) ≤ N := by exact_mod_cast hn
  have hN : 0 < (N:ℝ) := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have hs1 : s < 1 := hs'.trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have hd : ρ ((D:ℝ)*s) ≤ 1/(N:ℝ) := (near _ _).mpr ⟨z,hz⟩
  have hd' : ρ (((D:ℝ)+1)*s) ≤ 1/(N:ℝ) := (near _ _).mpr ⟨z,hz'⟩
  refine ⟨s,hs,hs',hd,hd',?_⟩
  have hu' : ∀ i, 1/(N:ℝ) < ρ ((u i:ℝ)*s) := by
    intro i
    obtain ⟨h₁,h₂⟩ := hu i
    have h₃ : (1:ℝ) ≤ u i := by exact_mod_cast h₁
    have h₄ : 5*(u i:ℝ) ≤ 4*N := by exact_mod_cast h₂
    have lower : 1/(N:ℝ) < (u i:ℝ)*s := hs.trans_le (le_mul_of_one_le_left hs0.le h₃)
    have upper : (u i:ℝ)*s ≤ 14/15 := by
      refine (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)).trans ?_
      field_simp
      linarith
    have small : 1/(N:ℝ) < 1/15 := by field_simp; linarith
    unfold ρ
    rw [Int.fract_eq_self.mpr ⟨by positivity,by linarith⟩]
    exact lt_min lower (by linarith)
  apply priorForest N p hn hp hnp s u v hs0 hs1 hu' hv E (fun _ => 2) (fun _ => 1)
  · intro i hi
    obtain ⟨j,hj,h⟩ := hpairs i hi
    have htwo : 2 < p := by nlinarith
    refine ⟨j,hj,by decide,by decide,htwo,by decide,?_⟩
    rcases h with h | h
    · refine ⟨1,-(D:ℤ),Or.inl rfl,?_,?_⟩
      · rw [h]; push_cast; ring
      · apply (near _ _).mpr
        refine ⟨-z,?_⟩
        push_cast
        rw [show -(D:ℝ)*s - -z = -((D:ℝ)*s-z) by ring, abs_neg]
        norm_num
        simpa only [one_div] using hz
    · refine ⟨1,-((D:ℤ)+1),Or.inl rfl,?_,?_⟩
      · rw [h]; push_cast; ring
      · apply (near _ _).mpr
        refine ⟨-z,?_⟩
        push_cast
        rw [show -((D:ℝ)+1)*s - -z = -(((D:ℝ)+1)*s-z) by ring, abs_neg]
        norm_num
        simpa only [one_div] using hz'
  · rw [Finset.sum_const, smul_eq_mul]
    exact room hn hnp rfl rfl hE
