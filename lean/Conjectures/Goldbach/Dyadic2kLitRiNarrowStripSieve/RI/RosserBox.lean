import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.ComplexPrimeBox

/-!
The integer comparisons for the Rosser sieve are adapted from the Goldbach
workbench's `Conjectures.Cuts.Task24493166608cc9fd082eccfc`.
-/

namespace Dyadic2k.RI
noncomputable section

open Finset

open Finset in
theorem rounded_product_cut {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (hp : ∀ i∈S,0<p i) {D U : ℕ} (hD : 2≤D) (hU : (S.card+2)*D≤U) :
    (∏ i∈S,p i)<D ↔ (∑ i∈S,⌊(U:ℝ)*Real.log (p i)⌋₊)+S.card≤⌊(U:ℝ)*Real.log D⌋₊ := by
  classical
  let m := ∏ i∈S,p i
  let t := ∑ i∈S,⌊(U:ℝ)*Real.log (p i)⌋₊
  have hm : 0< m := prod_pos hp
  have he : Real.log (m:ℝ)=∑ i∈S,Real.log (p i) := by
    dsimp only [m]; rw [Nat.cast_prod,Real.log_prod (fun i hi => by exact_mod_cast (hp i hi).ne')]
  have h₁ : (t:ℝ)≤U*Real.log m := by
    dsimp only [t]; rw [Nat.cast_sum,he,mul_sum]
    exact sum_le_sum fun i hi => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hD' : (0:ℝ)<D := by exact_mod_cast (by omega : 0<D)
  have hU' : (0:ℝ)<U := by exact_mod_cast (show 0<U by have := Nat.mul_pos (by omega : 0<S.card+2) (by omega : 0<D); omega)
  change m<D ↔ t+S.card≤_
  constructor
  · intro h
    have hm' : (0:ℝ)< m := by exact_mod_cast hm
    have hmD : (m:ℝ)+1≤D := by exact_mod_cast (show m+1≤D by omega)
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hD' hm')
    rw [Real.log_div hD'.ne' hm'.ne',inv_div] at hl
    have hgap : 1/(D:ℝ)≤Real.log D-Real.log m := by
      apply le_trans _ hl; rw [le_sub_iff_add_le,←add_div,div_le_one hD']; linarith
    have hu : (S.card:ℝ)+2≤U/(D:ℝ) := (le_div_iff₀ hD').mpr (by exact_mod_cast hU)
    have hsave := mul_le_mul_of_nonneg_left hgap hU'.le
    apply (Nat.le_floor_iff (mul_nonneg hU'.le (Real.log_natCast_nonneg _))).mpr
    push_cast
    rw [mul_one_div] at hsave
    linarith only [hsave,h₁,hu]
  · intro h
    by_contra! hbad
    by_cases hs : S.Nonempty
    · have hh : U*Real.log m<(t:ℝ)+S.card := by
        dsimp only [t]; rw [Nat.cast_sum,he,mul_sum]
        have hlt := sum_lt_sum_of_nonempty hs (fun i _ => Nat.lt_floor_add_one ((U:ℝ)*Real.log (p i)))
        simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using hlt
      have hc := (Nat.le_floor_iff (mul_nonneg hU'.le (Real.log_natCast_nonneg _))).mp h
      push_cast at hc
      exact (not_lt.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log hD' (by exact_mod_cast hbad)) hU'.le)) (hh.trans_le hc)
    · have hem : m=1 := by simp [m,not_nonempty_iff_eq_empty.mp hs]
      omega

open Finset in
def tupleRosserCut {r : ℕ} (D : ℕ) (t : Bool) (x : Fin r → ℕ) : Prop :=
  StrictAnti x ∧ (∏ i,x i) < D ∧ ∀ i : Fin r,
    (if t then ¬Even (i.val+1) else Even (i.val+1)) → (∏ j∈Iic i,x j)*x i^2 < D

noncomputable def integerLog (U p : ℕ) := ⌊(U:ℝ)*Real.log p⌋₊+1
open Finset in
theorem integer_log_cut {ι : Type*} (S : Finset ι) (p : ι → ℕ) (hp : ∀ i∈S,0 < p i)
    {D U : ℕ} (hD : 2 ≤ D) (hU : (S.card+2)*D ≤ U) :
    (∏ i∈S,p i) < D ↔ (∑ i∈S,integerLog U (p i)) ≤ ⌊(U:ℝ)*Real.log D⌋₊ := by
  simpa only [integerLog,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using rounded_product_cut S p hp hD hU
open Finset in
theorem integer_log_rosser_cut {r D U : ℕ} (i : Fin r) (x : Fin r → ℕ) (hp : ∀ j,0 < x j)
    (hD : 2 ≤ D) (hU : (r+4)*D ≤ U) :
    (∏ j∈Iic i,x j)*x i^2 < D ↔
      (∑ j∈Iic i,integerLog U (x j))+2*integerLog U (x i) ≤ ⌊(U:ℝ)*Real.log D⌋₊ := by
  classical
  let S := (Iic i).disjSum (univ : Finset (Fin 2))
  let p : Fin r ⊕ Fin 2 → ℕ := Sum.elim x (fun _ => x i)
  have hsize : S.card+2 ≤ r+4 := by
    dsimp only [S]; rw [card_disjSum,card_univ,Fintype.card_fin]
    have hh : (Iic i).card ≤ r := (card_le_univ (Iic i)).trans_eq (Fintype.card_fin r)
    omega
  have hh := integer_log_cut S p (fun a _ => by cases a with | inl j => exact hp j | inr j => exact hp i)
    hD ((Nat.mul_le_mul_right D hsize).trans hU)
  simpa only [S,p,prod_disjSum,sum_disjSum,Sum.elim_inl,Sum.elim_inr,prod_const,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] using hh
abbrev RosserRow (r : ℕ) := Unit ⊕ (Fin r ⊕ (Fin r × Fin r))
noncomputable def rowCutoff (N D U : ℕ) {r : ℕ} : RosserRow r → ℕ
  | .inl _ | .inr (.inl _) => ⌊(U:ℝ)*Real.log D⌋₊
  | .inr (.inr _) => N-1
open scoped Classical in
noncomputable def rowCoordinate (N U : ℕ) (t : Bool) {r : ℕ} : RosserRow r → Fin r → ℕ → ℕ
  | .inl _, _, p => integerLog U p
  | .inr (.inl i), j, p =>
    if (if t then ¬Even (i.val+1) else Even (i.val+1)) then
      (if j ≤ i then integerLog U p else 0)+(if j=i then 2*integerLog U p else 0)
    else 0
  | .inr (.inr (i,j)), k, p =>
    if i < j then (if k=i then N-p else 0)+(if k=j then p else 0) else 0
open Finset in
theorem rosser_rows_iff {N D U r : ℕ} (hN : 0 < N) (hD : 2 ≤ D) (hU : (r+4)*D ≤ U)
    (t : Bool) (x : Fin r → ℕ) (hx : ∀ i,0 < x i ∧ x i ≤ N) :
    tupleRosserCut D t x ↔ ∀ s : RosserRow r,(∑ i,rowCoordinate N U t s i (x i)) ≤ rowCutoff N D U s := by
  classical
  let checked := fun i : Fin r => if t then ¬Even (i.val+1) else Even (i.val+1)
  have hfull : (∏ i,x i) < D ↔ (∑ i,rowCoordinate N U t (.inl ()) i (x i)) ≤ rowCutoff (r:=r) N D U (.inl ()) := by
    change _ ↔ ∑ i,integerLog U (x i) ≤ ⌊(U:ℝ)*Real.log D⌋₊
    exact integer_log_cut univ x (fun i _ => (hx i).1) hD ((Nat.mul_le_mul_right D (by simp [Fintype.card_fin])).trans hU)
  have hind (i : Fin r) :
      (checked i → (∏ j∈Iic i,x j)*x i^2 < D) ↔
        (∑ j,rowCoordinate N U t (.inr (.inl i)) j (x j)) ≤ rowCutoff N D U (.inr (.inl i)) := by
    by_cases h : checked i
    · rw [imp_iff_right h,integer_log_rosser_cut i x (fun j => (hx j).1) hD hU]
      have hs : univ.filter (fun j : Fin r => j ≤ i)=Iic i := by ext j; simp
      dsimp only [rowCoordinate,rowCutoff,checked] at *
      simp only [ite_eq_left h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,←sum_filter,hs]
    · dsimp only [rowCoordinate,rowCutoff,checked] at *
      simp only [h, ite_false, false_implies, sum_const_zero, Nat.zero_le]
  have hord (i j : Fin r) :
      (i < j → x j < x i) ↔ (∑ k,rowCoordinate N U t (.inr (.inr (i,j))) k (x k)) ≤ rowCutoff N D U (.inr (.inr (i,j))) := by
    by_cases h : i < j
    · dsimp only [rowCoordinate,rowCutoff]; simp only [imp_iff_right h,ite_eq_left h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      have h₁ := (hx i).2; omega
    · simp [rowCoordinate,rowCutoff,h]
  constructor
  · rintro ⟨hanti,hprod,hpre⟩ (z|i|⟨i,j⟩)
    · cases z; exact hfull.mp hprod
    · exact (hind i).mp (hpre i)
    · exact (hord i j).mp (fun hij => hanti hij)
  · intro h; exact ⟨fun i j hij => (hord i j).mpr (h _) hij,hfull.mpr (h _),fun i => (hind i).mpr (h _)⟩
def primeBin (P : Finset ℕ) (j : ℕ) := P.filter fun p => Nat.log 2 p = j

def binEnd (j : ℕ) : ℕ := 2 ^ (j + 1)

private theorem bin_end_bounds {P : Finset ℕ} {p j : ℕ} (hp : p ∈ primeBin P j)
    (hp' : 0 < p) : p ≤ binEnd j ∧ binEnd j ≤ 2 * p := by
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hp
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le, ?_⟩
  dsimp only [binEnd]
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hp'.ne')

def rosserGridScale (N r : ℕ) := (r+4)*(N+1)
def rosserGridModulus (N r : ℕ) :=
  (r+4)*(3*(rosserGridScale N r*N+1)+2*N+1)+2
instance (N r : ℕ) : NeZero (rosserGridModulus N r) :=
  ⟨by unfold rosserGridModulus; omega⟩
theorem grid_log_bound {p N : ℕ} (hp : 0 < p) (hpN : p ≤ N) (U : ℕ) : integerLog U p ≤ U*N+1 := by
  have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg U) (Real.log_natCast_nonneg p))
  have h₂ := Real.log_le_sub_one_of_pos (by exact_mod_cast hp : (0:ℝ) < p)
  have hlog : Real.log p ≤ (N:ℝ) := by linarith only [h₂,show (p:ℝ) ≤ N by exact_mod_cast hpN]
  have h := h₁.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg U))
  dsimp only [integerLog]; exact Nat.succ_le_succ (by exact_mod_cast h)
open Finset in
theorem rosser_grid_size {N D r : ℕ} (hN : 1 < N) (hD : 2 ≤ D) (hDN : D ≤ N) (t : Bool) :
    let U := rosserGridScale N r
    let q := rosserGridModulus N r
    (∀ s : RosserRow r,rowCutoff N D U s+1 < q) ∧
    ∀ x : Fin r → ℕ,(∀ i,0 < x i ∧ x i ≤ N) → ∀ s : RosserRow r,(∑ i,rowCoordinate N U t s i (x i))+1 < q := by
  classical
  intro U q
  let B := U*N+1
  let V := 3*B+2*N+1
  have hV : 0 < V := by dsimp only [V]; omega
  have he : q=(r+4)*V+2 := rfl
  have hQ : V+1 < q := by rw [he]; nlinarith only [Nat.zero_le (r*V),hV]
  have hcut := grid_log_bound (by omega : 0 < D) hDN U
  change ⌊(U:ℝ)*Real.log D⌋₊+1 ≤ B at hcut
  constructor
  · rintro (z|i|⟨i,j⟩) <;> dsimp only [rowCutoff] <;> apply lt_of_le_of_lt _ hQ <;> dsimp only [V] <;> omega
  · intro x hx s
    have hv (i : Fin r) : rowCoordinate N U t s i (x i) ≤ V := by
      have h := grid_log_bound (hx i).1 (hx i).2 U; change integerLog U (x i) ≤ B at h
      have hxi := (hx i).2
      rcases s with _|s
      · change integerLog U (x i) ≤ V; dsimp only [V]; omega
      · rcases s with j|⟨j,k⟩ <;> dsimp only [rowCoordinate,V] <;> split_ifs <;> omega
    have hh := sum_le_sum (s:=univ) (fun i _ => hv i)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
    rw [he]; nlinarith only [hh,Nat.zero_le V]
open scoped Classical in
open Finset in
noncomputable def rosserBoxCount {r : ℕ} (P : Finset ℕ) (j : Fin r → ℕ) (D : ℕ) (t : Bool) (d : ℕ) : ℂ :=
  ∑ x∈Fintype.piFinset (fun i => primeBin P (j i)),if tupleRosserCut D t x ∧ (∏ i,x i)=d then 1 else 0

private theorem prefixSquareBound_iff_take {ι : Type*} (size : ι → ℕ) (ps : List ι)
    (acc level : ℕ) : prefixSquareBound size acc level ps ↔
      ∀ j : ℕ, ∀ hj : j < ps.length,
        acc * ((ps.take j).map size).prod * (size ps[j]) ^ 2 ≤ level := by
  induction ps generalizing acc with
  | nil => simp [prefixSquareBound]
  | cons p ps ih =>
    rw [prefixSquareBound, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ (j | j) hj
      · simpa [pow_two, mul_assoc] using h₁
      · have hj' : j < ps.length := by simpa using hj
        simpa [mul_assoc] using h₂ j hj'
    · intro h
      constructor
      · have hz := h 0 (by simp)
        change acc * 1 * (size p) ^ 2 ≤ level at hz
        simpa [pow_two, mul_assoc] using hz
      · intro j hj
        have hs := h (j + 1) (by simpa using hj)
        change acc * (size p * ((ps.take j).map size).prod) * (size ps[j]) ^ 2 ≤ level at hs
        simpa [mul_assoc] using hs

private theorem rosser_tuple_prefix_square {r D : ℕ} (t : Bool) {x : Fin r → ℕ}
    (h : tupleRosserCut D t x) (hp : ∀ i, (x i).Prime)
    (hhead : t = false → ∀ i, x i ^ 2 ≤ D) (i : Fin r) :
    (∏ j ∈ Iio i, x j) * x i ^ 2 ≤ D := by
  classical
  let checked := fun j : Fin r => if t then ¬ Even (j.val + 1) else Even (j.val + 1)
  by_cases hcheck : checked i
  · have hi := (h.2.2 i hcheck).le
    have he : Iic i = insert i (Iio i) := by
      ext z
      simp [le_iff_lt_or_eq, or_comm, eq_comm]
    rw [he, prod_insert (by simp)] at hi
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (hp i).pos)).trans hi
  · by_cases hi : i.val = 0
    · have he : Iio i = ∅ := by
        ext j
        simp only [mem_Iio, notMem_empty, iff_false]
        change ¬ j.val < i.val
        omega
      rw [he, prod_empty, one_mul]
      cases t
      · exact hhead rfl i
      · exfalso
        exact hcheck (by simp [checked, hi])
    · let j : Fin r := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hnext : i.val + 1 = (j.val + 1) + 1 := by omega
      have hjcheck : checked j := by
        cases t
        · change ¬ Even (i.val + 1) at hcheck
          change Even (j.val + 1)
          rwa [hnext, Nat.even_add_one, not_not] at hcheck
        · change ¬ ¬ Even (i.val + 1) at hcheck
          change ¬ Even (j.val + 1)
          rwa [hnext, not_not, Nat.even_add_one] at hcheck
      have hji : j < i := by change j.val < i.val; omega
      have hprod : Iic j = Iio i := by
        ext k
        simp only [mem_Iic, mem_Iio]
        change k.val ≤ j.val ↔ k.val < i.val
        omega
      have hh := (h.2.2 j hjcheck).le
      rw [hprod] at hh
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.1 hji).le 2)).trans hh

private theorem dyadic_box_prefix {r D u A B : ℕ} (t : Bool) (j : Fin r → ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    {x : Fin r → ℕ} (hx : ∀ i, x i ∈ primeBin P (j i)) (hc : tupleRosserCut D t x)
    (hlevel : u * (2 ^ (r + 2) * D) ≤ A * B) :
    prefixSquareBound (fun i => binEnd (j i)) (u * 1) (A * B) (List.finRange r) := by
  classical
  apply (prefixSquareBound_iff_take _ _ _ _).mpr
  intro n hn
  let i : Fin r := ⟨n, by simpa only [List.length_finRange] using hn⟩
  let I := (List.finRange r).take n
  have hI : I.toFinset = Iio i := by
    ext k
    rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt (List.mem_finRange k),
      List.idxOf_finRange, mem_Iio]
    rfl
  have hpr (i : Fin r) := hp _ (mem_filter.mp (hx i)).1
  have ht (i : Fin r) := (bin_end_bounds (hx i) (hpr i).pos).2
  have hrow := rosser_tuple_prefix_square t hc hpr
    (fun h k => hhead h _ (mem_filter.mp (hx k)).1) i
  have hprod : (∏ k ∈ Iio i, binEnd (j k)) ≤ 2 ^ (Iio i).card * (∏ k ∈ Iio i, x k) := by
    apply (prod_le_prod (fun k (_ : k ∈ Iio i) => ht k)).trans_eq
    rw [prod_mul_distrib, prod_const]
  have hcnt : (Iio i).card ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin r)
  have h₁ := Nat.mul_le_mul hprod (Nat.pow_le_pow_left (ht i) 2)
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hcnt) hrow
  have hnat : (∏ k ∈ Iio i, binEnd (j k)) * binEnd (j i) ^ 2 ≤ 2 ^ (r + 2) * D := by
    apply h₁.trans
    calc
      _ = 4 * (2 ^ (Iio i).card * ((∏ k ∈ Iio i, x k) * x i ^ 2)) := by ring
      _ ≤ 4 * (2 ^ r * D) := Nat.mul_le_mul_left 4 h₂
      _ = _ := by rw [pow_add]; ring
  have he : ((List.finRange r)[n]'hn) = i := by apply Fin.ext; simp [i]
  have hnd : I.Nodup := (List.nodup_finRange r).take
  rw [he, ← List.prod_toFinset (fun k => binEnd (j k)) hnd, hI, mul_one, mul_assoc]
  exact (Nat.mul_le_mul_left u hnat).trans hlevel

/-- The exact Rosser inequalities inside one dyadic box are the integer masks
    used by the Fourier factorization. -/
theorem rosserBoxCount_eq_mask {r N D : ℕ} (t : Bool) (P : Finset ℕ) (j : Fin r → ℕ)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N) (n : ℕ) :
    rosserBoxCount P j D t n = maskedPrimeBox (fun i => primeBin P (j i))
      (rowCutoff N D (rosserGridScale N r)) (rowCoordinate N (rosserGridScale N r) t) n := by
  classical
  unfold rosserBoxCount maskedPrimeBox
  apply sum_congr rfl
  intro x hx
  have hx' (i : Fin r) := hp _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hu : (r + 4) * D ≤ rosserGridScale N r :=
    Nat.mul_le_mul_left _ (hDN.trans (Nat.le_succ _))
  have he := rosser_rows_iff (by omega : 0 < N) hD hu t x (fun i => ⟨(hx' i).1.pos, (hx' i).2⟩)
  by_cases hc : tupleRosserCut D t x
  · rw [prod_eq_one (fun k _ => ite_eq_left (he.mp hc k)), one_mul]
    by_cases hn : n = ∏ i, x i <;> simp [hc, hn, eq_comm]
  · obtain ⟨k, hk⟩ := not_forall.mp (fun hs => hc (he.mpr hs))
    rw [prod_eq_zero (mem_univ k) (ite_eq_right hk), zero_mul]
    simp [hc]

theorem rosser_box_real_split {r N D A B u J : ℕ} (t : Bool) (P : Finset ℕ) (j : Fin r → ℕ)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N)
    (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    (hbox : ∃ x ∈ Fintype.piFinset (fun i => primeBin P (j i)), tupleRosserCut D t x)
    (hlevel : u * (2 ^ (r + 2) * D) ≤ A * B)
    (seed : ArithmeticFunction ℂ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J) :
    ∃ (M : ℕ) (w : Fin M → ℝ) (α β : Fin M → ℕ → ℝ),
      (∑ i, |w i|) ≤ 4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r) ∧
      (∀ i n, |α i n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1)) ∧
      (∀ i n, (A < n → α i n = 0) ∧ (B < n → β i n = 0)) ∧
      ∀ n ∈ S, (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D t (n / d)).re =
        ∑ i, w i * ∑ d ∈ n.divisors, α i d * β i (n / d) := by
  classical
  obtain ⟨x, hx, hxlegal⟩ := hbox
  have hcut := dyadic_box_prefix t j P (fun p hp' => (hp p hp').1) hhead
    (Fintype.mem_piFinset.mp hx) hxlegal hlevel
  have hgrid := rosser_grid_size (r := r) (by omega : 1 < N) hD hDN t
  have hP₀ (i : Fin r) (p : ℕ) (hp' : p ∈ primeBin P (j i)) := hp p (mem_filter.mp hp').1
  simp_rw [rosserBoxCount_eq_mask t P j hD hDN hp]
  exact masked_prime_box_real_split (fun i => primeBin P (j i))
    (rowCutoff N D (rosserGridScale N r)) (rowCoordinate N (rosserGridScale N r) t)
    (fun i => binEnd (j i)) seed S
    (fun i p hp' => ⟨(hP₀ i p hp').1, (bin_end_bounds hp' (hP₀ i p hp').1.pos).1⟩)
    hseed hseedBound hu hB hcut hgrid.1
    (fun y hy => hgrid.2 y (fun i =>
      let p := hP₀ i (y i) (Fintype.mem_piFinset.mp hy i)
      ⟨p.1.pos, p.2⟩))

end
end Dyadic2k.RI
