import Mathlib
-- Prime sieve and bit counting adapted from team109, Conjectures.Cuts.Refute2fd7e22374bd7d6ae2c1c2b6.
-- Reflected sieve adapted from the local Astra gn20 simple idempotent operation proof.
namespace CubicRows
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

def sieve : ℕ → ℕ
  | 0 => 3
  | j+1 => let d := j+2
           sieve j ||| (pat d (18 - Nat.log 2 d) <<< (2*d))
def primes := (2^207532 - 1) ^^^ (sieve 455 &&& (2^207532-1))
lemma span (d : ℕ) (hd : 2 ≤ d) : 207532 ≤ d * 2^(18 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^18 := by decide
    _ ≤ 2^(Nat.log 2 d + (18 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma sieve_hit (p j : ℕ) (hp : p < 207532) :
    (sieve j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩
  | succ j ih =>
    simp only [sieve, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, pattern (j+2) _ _ (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|⟨h,-,he⟩)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h,(Nat.dvd_sub_iff_left h (dvd_mul_left _ _)).mp he⟩
    · rintro (h|⟨d,h,h',he,hv⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d
        have := span (j+2) (by omega)
        exact .inr ⟨he,by omega,(Nat.dvd_sub_iff_left he (dvd_mul_left _ _)).mpr hv⟩
      · exact .inl (.inr ⟨d,h,by omega,he,hv⟩)

lemma correct (p : ℕ) : primes.testBit p = true ↔ p < 207532 ∧ p.Prime := by
  simp only [primes, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 207532
  · simp [hp, ← Bool.not_eq_true, sieve_hit p 455 hp]
    constructor
    · rintro ⟨h, he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 207532 ≤ 456 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt];decide
      exact he d hd (by omega) (by omega) hv
    · intro a
      refine ⟨a.two_le, fun d hd _ h hv => ?_⟩
      have := a.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]

def pcAux (d k x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pcAux d k x i + ((x >>> i) &&& pat d k) % (2^d-1)
def pc (d k x : ℕ) := pcAux d k x d
def bits (x l : ℕ) := (range l).filter (fun i => x.testBit i)
lemma lane {d : ℕ} (_hd : 0 < d) (y : ℕ)
    (hy : ∀ p, y.testBit p = true → d ∣ p) (l : ℕ) :
    y % 2^l ≡ (bits y l).card [MOD 2^d-1] := by
  induction l with
  | zero => simp [bits,Nat.mod_one];rfl
  | succ l ih =>
    have e := Nat.mod_add_div (y % (2^l*2)) (2^l)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
    rw [pow_succ,← e]
    unfold bits at *
    rw [range_add_one,filter_insert]
    by_cases h : y.testBit l = true
    · have a := hy l h
      have b : y / 2^l % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
      rw [ite_eq_left h,card_insert_of_notMem (by simp),b,mul_one]
      apply ih.add
      obtain ⟨u,rfl⟩ := a
      have hh : 1 ≤ 2^d := Nat.one_le_two_pow
      have hm : 1 ≡ 2^d [MOD 2^d-1] := (Nat.modEq_iff_dvd' hh).mpr (dvd_refl _)
      rw [pow_mul]
      simpa using (hm.pow u).symm
    · have a : y / 2^l % 2 ≠ 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
      rw [ite_eq_right h,show y / 2^l % 2 = 0 by omega,mul_zero,add_zero]
      exact ih

lemma auxSum (d k x i : ℕ) :
    pcAux d k x i = ∑ r ∈ range i, ((x >>> r) &&& pat d k) % (2^d-1) := by
  induction i with
  | zero => simp [pcAux]
  | succ i ih => rw [pcAux,ih,sum_range_succ]

lemma fast {d k x l : ℕ} (hd : 0 < d) (hl : l ≤ d*2^k)
    (hs : l < 2^d-1) (hx : x < 2^l) : pc d k x = (bits x l).card := by
  unfold pc
  rw [auxSum]
  symm
  have e := sum_card_fiberwise_eq_card_filter (bits x l) (range d) (fun p => p % d)
  rw [filter_true_of_mem (by intro p _; exact mem_range.mpr (Nat.mod_lt _ hd))] at e
  rw [← e]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  let y := (x >>> r) &&& pat d k
  have ly : y < 2^l := lt_of_le_of_lt (Nat.and_le_left.trans (Nat.shiftRight_le x _)) hx
  have hy (p : ℕ) : y.testBit p = true ↔ x.testBit (r+p) = true ∧ p < d*2^k ∧ d ∣ p := by
    simp only [y,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_shiftRight,pattern d k p hd]
  have u := lane hd y (fun p h => ((hy p).mp h).2.2) l
  have ll : (bits y l).card < 2^d-1 := lt_of_le_of_lt
    ((card_filter_le _ _).trans (card_range l).le) hs
  unfold Nat.ModEq at u
  rw [Nat.mod_eq_of_lt ly,Nat.mod_eq_of_lt ll] at u
  rw [u]
  symm
  refine card_bij' (fun i _ => r+i) (fun p _ => p-r) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := (hy i).mp (mem_filter.mp hi).2
    have le : r+i < l := by
      by_contra! he
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) he))] at h1
      contradiction
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr le,h1⟩,by simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd h3,Nat.mod_eq_of_lt hr']⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hl',he⟩ := mem_filter.mp h1
    have ht := mem_range.mp hl'
    have hh : r ≤ p := h2 ▸ Nat.mod_le p d
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(hy _).mpr ⟨by rwa [Nat.add_sub_of_le hh],
      by omega,(Nat.modEq_iff_dvd' hh).mp (by rw [← h2];exact Nat.mod_modEq _ _)⟩⟩
  · intros;omega
  · intro p hp
    exact Nat.add_sub_of_le ((mem_filter.mp hp).2 ▸ Nat.mod_le _ _)

def row (d : ℕ) := (pat d (18 - Nat.log 2 d) <<< (207532 % d)) &&& (2^(207533-2*d)-1)
def rev : ℕ → ℕ
  | 0 => 2^207531
  | j+1 => rev j ||| row (j+2)
def front := primes ^^^ 4
def back := (2^207530-1) &&& ((2^207530-1) ^^^ (rev 455 ||| 1))
def col (i : ℕ) := front &&& (back <<< (6*i))

lemma reflected (p j : ℕ) (hp : p < 207532) :
    (rev j).testBit p = (sieve j).testBit (207532-p) := by
  induction j with
  | zero =>
    rw [rev,sieve,show (3:ℕ) = 2^2 - 1 by rfl,Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow]
    simp only [decide_eq_decide]
    omega
  | succ j ih =>
    have := span (j+2) (by omega)
    simp only [rev,sieve,Nat.testBit_lor,ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [row,Nat.testBit_land,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq,pattern (j+2) _ _ (by omega)]
    by_cases hu : 2*(j+2) ≤ 207532-p
    · rw [Nat.dvd_sub_iff_left hu (dvd_mul_left _ _), ← Nat.modEq_iff_dvd' hp.le]
      constructor
      · rintro ⟨⟨h,-,he⟩,-⟩
        exact ⟨hu,by omega,((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)⟩
      · rintro ⟨-,-,h⟩
        have e : p % (j+2) = 207532 % (j+2) := h
        have he : 207532 % (j+2) ≤ p := e ▸ Nat.mod_le p _
        exact ⟨⟨he,by omega,(Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩,by omega⟩
    · omega

def pool := (Ico 3 207532).filter Nat.Prime

lemma front_spec (p : ℕ) : front.testBit p = true ↔ p ∈ pool := by
  rw [front,Nat.testBit_xor,show (4:ℕ) = 2^2 by rfl,Nat.testBit_two_pow]
  by_cases h : p = 2
  · subst p
    rw [(correct 2).mpr ⟨by decide,Nat.prime_two⟩]
    simp [pool]
  · simp only [show (2:ℕ) ≠ p from Ne.symm h,decide_false,Bool.xor_false,correct,
      pool,mem_filter,mem_Ico]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨by have := b.two_le; omega,a⟩,b⟩,fun ⟨a,b⟩ => ⟨a.2,b⟩⟩

lemma back_spec (p : ℕ) : back.testBit p = true ↔ 207532-p ∈ pool := by
  simp only [back,Nat.testBit_land,Nat.testBit_two_pow_sub_one,Nat.testBit_xor,
    Nat.testBit_lor,Bool.and_eq_true,decide_eq_true_eq,
    pool,mem_filter,mem_Ico]
  by_cases h : p < 207530
  · by_cases hz : p = 0
    · subst p; simp
    have ht : 207532-p < 207532 := by omega
    have e := correct (207532-p)
    simp only [primes,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
      decide_true,Bool.and_true, ht,true_and] at e
    rw [reflected p 455 (by omega)]
    have ho : (1:ℕ).testBit p = false := by
      rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]; exact hz
    simp only [h,decide_true,ho,Bool.or_false,true_and,show 3 ≤ 207532-p by omega,ht, and_self,e]
  · omega

abbrev Index := Fin 10

def supp (p : ℕ) := (univ : Finset Index).filter (fun i => 207532+6*i.val-p ∈ pool)
lemma column_spec (p : ℕ) (i : Index) (hp : p < 207532) :
    (col i.val).testBit p = true ↔ p ∈ pool ∧ i ∈ supp p := by
  simp only [col,Nat.testBit_land,Nat.testBit_shiftLeft,Bool.and_eq_true,front_spec,
    decide_eq_true_eq,back_spec,supp,mem_filter,mem_univ,true_and]
  by_cases h : 6*i.val ≤ p
  · rw [show 207532 - (p - 6*i.val) = 207532 + 6*i.val - p by omega, and_iff_right h]
  · have e : 207532+6*i.val-p ∉ pool := by simp [pool,show ¬ 207532+6*i.val-p < 207532 by omega]
    simp [h,e]


def oddRows : List (Finset Index) := [
  {0,1,3},
  {0,1,5},
  {0,1,8},
  {0,2,3},
  {0,2,5},
  {0,2,6},
  {0,2,8},
  {0,3,4},
  {0,3,6},
  {0,3,8},
  {0,4,8},
  {0,5,8},
  {0,5,9},
  {0,6,8},
  {0,6,9},
  {0,7,8},
  {0,7,9},
  {0,8,9},
  {1,2,3},
  {1,2,5},
  {1,2,7},
  {1,2,8},
  {1,3,4},
  {1,3,6},
  {1,3,8},
  {1,3,9},
  {1,4,5},
  {1,4,7},
  {1,4,8},
  {1,5,6},
  {1,5,7},
  {1,5,8},
  {1,5,9},
  {1,6,7},
  {1,6,8},
  {1,6,9},
  {1,7,9},
  {1,8,9},
  {2,3,5},
  {2,4,5},
  {2,4,6},
  {2,5,6},
  {2,5,9},
  {2,6,9},
  {2,7,8},
  {3,4,5},
  {3,5,7},
  {3,5,8},
  {3,6,9},
  {3,7,8},
  {3,7,9},
  {3,8,9},
  {4,5,6},
  {4,5,7},
  {4,5,9},
  {4,6,7},
  {4,6,9},
  {4,7,8},
  {5,6,7},
  {5,6,8},
  {5,6,9},
  {5,7,8},
  {5,7,9},
  {5,8,9},
  {6,7,8},
  {7,8,9}]
def evenRows : List (Finset Index) := [
  {0,1,2},
  {0,1,4},
  {0,1,6},
  {0,1,7},
  {0,1,9},
  {0,2,4},
  {0,2,7},
  {0,2,9},
  {0,3,5},
  {0,3,7},
  {0,3,9},
  {0,4,5},
  {0,4,6},
  {0,4,7},
  {0,4,9},
  {0,5,6},
  {0,5,7},
  {0,6,7},
  {1,2,4},
  {1,2,6},
  {1,2,9},
  {1,3,5},
  {1,3,7},
  {1,4,6},
  {1,4,9},
  {1,7,8},
  {2,3,4},
  {2,3,6},
  {2,3,7},
  {2,3,8},
  {2,3,9},
  {2,4,7},
  {2,4,8},
  {2,4,9},
  {2,5,7},
  {2,5,8},
  {2,6,7},
  {2,6,8},
  {2,7,9},
  {2,8,9},
  {3,4,6},
  {3,4,7},
  {3,4,8},
  {3,4,9},
  {3,5,6},
  {3,5,9},
  {3,6,7},
  {3,6,8},
  {4,5,8},
  {4,6,8},
  {4,7,9},
  {4,8,9},
  {6,7,9},
  {6,8,9}]
def columns : List Index := [0,1,2,3,4,5,6,7,8,9]

def selectRows (s : Finset Index) : List Index → ℕ
  | [] => front
  | i :: tail =>
    let w := selectRows s tail
    if i ∈ s then w &&& col i.val else w ^^^ (w &&& col i.val)

def checkRows (r : ℕ) (s : Finset Index) : Bool :=
  decide (s.card = 3) && (pc 18 14 (selectRows s columns) % 2 == r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma certified : oddRows.all (checkRows 1) = true ∧ evenRows.all (checkRows 0) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma distinct : (oddRows ++ evenRows).Nodup := by
  decide +kernel

lemma column_all (i : Index) : i ∈ columns := by
  revert i
  decide +kernel

lemma selected (s : Finset Index) (p : ℕ) (hp : p < 207532) (l : List Index) :
    (selectRows s l).testBit p = true ↔
      p ∈ pool ∧ ∀ i ∈ l, (i ∈ supp p ↔ i ∈ s) := by
  induction l with
  | nil => simp [selectRows,front_spec]
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp only [selectRows,if_true,Nat.testBit_land,Bool.and_eq_true,ih,column_spec p i hp,
        List.forall_mem_cons,h,iff_true]
      tauto
    · have z (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ ¬ y = true := by
        cases x <;> cases y <;> decide
      simp only [selectRows,if_false,Nat.testBit_xor,Nat.testBit_land,z,ih,column_spec p i hp,
        List.forall_mem_cons,h,iff_false]
      tauto

def fiber (s : Finset Index) := pool.filter (fun p => supp p = s)

lemma count_spec (s : Finset Index) : pc 18 14 (selectRows s columns) = (fiber s).card := by
  have bound : front < 2^207532 := by
    by_contra! h
    obtain ⟨p,hp,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
    exact (not_lt_of_ge hp) (mem_Ico.mp (mem_filter.mp ((front_spec _).mp he)).1).2
  have le (l : List Index) : selectRows s l < 2^207532 := by
    induction l with
    | nil => exact bound
    | cons i l ih =>
      rw [selectRows]
      split
      · exact lt_of_le_of_lt Nat.and_le_left ih
      · apply lt_of_le_of_lt _ ih
        apply Nat.le_of_testBit
        intro j
        rw [Nat.testBit_xor,Nat.testBit_land]
        cases (selectRows s l).testBit j <;> cases (col i.val).testBit j <;> decide
  rw [fast (d := 18) (k := 14) (l := 207532) (by decide) (by decide) (by decide) (le columns)]
  apply congrArg Finset.card
  apply Finset.ext
  intro p
  rw [bits,mem_filter,fiber,mem_filter,mem_range]
  by_cases hp : p < 207532
  · rw [and_iff_right hp, selected s p hp]
    exact and_congr_right fun _ => ⟨fun h => Finset.ext (fun i => h i (column_all i)),
      fun he i _ => by rw [he]⟩
  · simp [hp,show p ∉ pool by simp [pool,hp]]

lemma rowdata {r : ℕ} {l : List (Finset Index)} (h : l.all (checkRows r) = true)
    {s : Finset Index} (hs : s ∈ l) :
    s.card = 3 ∧ ((fiber s).card : ZMod 2) = r := by
  have e := List.all_eq_true.mp h s hs
  simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,count_spec] at e
  exact ⟨e.1, by rw [← ZMod.natCast_mod, e.2]⟩

lemma exhaustive : (oddRows ++ evenRows).toFinset = powersetCard 3 (univ : Finset Index) := by
  apply eq_of_subset_of_card_le
  · intro s hs
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rcases List.mem_append.mp (List.mem_toFinset.mp hs) with h|h
    · exact (rowdata certified.1 h).1
    · exact (rowdata certified.2 h).1
  · rw [List.toFinset_card_of_nodup distinct,card_powersetCard,card_univ,Fintype.card_fin]
    decide +kernel

abbrev Vec := Index → ZMod 2
def phase (x : Vec) := ∑ p ∈ pool.filter (fun p => (supp p).card = 3), ∏ i ∈ supp p, x i

lemma reduce_phase (x : Vec) :
    phase x = (oddRows.map (fun s => ∏ i ∈ s, x i)).sum := by
  have ht := sum_fiberwise_eq_sum_filter' pool (oddRows ++ evenRows).toFinset supp
    (fun s => ∏ i ∈ s, x i)
  have he : pool.filter (fun p => supp p ∈ (oddRows ++ evenRows).toFinset) =
      pool.filter (fun p => (supp p).card = 3) := by
    ext p
    simp only [mem_filter,exhaustive,mem_powersetCard,subset_univ,true_and]
  rw [he] at ht
  obtain ⟨no,_,ds⟩ := List.nodup_append'.mp distinct
  have hd : Disjoint oddRows.toFinset evenRows.toFinset := by
    exact disjoint_left.mpr fun _ a b => ds (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)
  rw [phase,← ht,List.toFinset_append,sum_union hd,← List.sum_toFinset _ no]
  simp only [sum_const,nsmul_eq_mul]
  change (∑ s ∈ oddRows.toFinset, ((fiber s).card : ZMod 2) * ∏ i ∈ s, x i) +
    (∑ s ∈ evenRows.toFinset, ((fiber s).card : ZMod 2) * ∏ i ∈ s, x i) = _
  rw [sum_eq_zero (s := evenRows.toFinset) (by
    intro s hs
    rw [(rowdata certified.2 (List.mem_toFinset.mp hs)).2,Nat.cast_zero,zero_mul]),add_zero]
  refine sum_congr rfl fun s hs => ?_
  rw [(rowdata certified.1 (List.mem_toFinset.mp hs)).2,Nat.cast_one,one_mul]

def move : Vec := fun i => if i = 2 ∨ i = 4 then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma derivative (x : Vec) :
    phase (x+move) = phase x + (x 5+x 6)*(1+x 0+x 2+x 4+x 7) := by
  rw [reduce_phase,reduce_phase]
  simp [oddRows,Pi.add_apply,move,Fin.ext_iff]
  grind

def keep (x : Vec) : Fin 8 → ZMod 2 := ![x 1,x 2,x 3,x 4,x 6,x 7,x 8,x 9]

lemma forced (x : Vec) (h : phase (x+move) ≠ phase x) :
    x 5 + x 6 = 1 ∧ 1 + x 0 + x 2 + x 4 + x 7 = 1 := by
  have b : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [derivative] at h
  constructor
  · apply b
    intro hz
    exact h (by rw [hz,zero_mul,add_zero])
  · apply b
    intro hz
    exact h (by rw [hz,mul_zero,add_zero])

lemma small :
    ((univ : Finset Vec).filter (fun x => phase (x+move) ≠ phase x)).card ≤ 256 := by
  have n : (univ : Finset (Fin 8 → ZMod 2)).card = 256 := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    decide
  rw [← n]
  apply card_le_card_of_injOn keep (fun _ _ => mem_univ _)
  intro x hx y hy h
  obtain ⟨h1,h2⟩ := forced x (mem_filter.mp hx).2
  obtain ⟨h3,h4⟩ := forced y (mem_filter.mp hy).2
  have e1 : x 1 = y 1 := congrFun h 0
  have e2 : x 2 = y 2 := congrFun h 1
  have e3 : x 3 = y 3 := congrFun h 2
  have e4 : x 4 = y 4 := congrFun h 3
  have e6 : x 6 = y 6 := congrFun h 4
  have e7 : x 7 = y 7 := congrFun h 5
  have e8 : x 8 = y 8 := congrFun h 6
  have e9 : x 9 = y 9 := congrFun h 7
  rw [e6] at h1
  rw [e2,e4,e7] at h2
  have e5 := add_right_cancel (h1.trans h3.symm)
  have e0 := add_left_cancel (add_right_cancel (add_right_cancel (add_right_cancel (h2.trans h4.symm))))
  funext i
  fin_cases i <;> assumption

end CubicRows
open CubicRows

theorem Conjectures.Cuts.Refuteabdc19ae96001b7fadf68b53 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun p : ℕ => (Finset.univ : Finset (Fin 10)).filter
        (fun i => n+6*i.val-p ∈ P)
      let H := P.filter (fun p => (S p).card = 3)
      let F := fun x : Fin 10 → ZMod 2 => ∑ p ∈ H, ∏ i ∈ S p, x i
      ∀ u : Fin 10 → ZMod 2, u ≠ 0 →
        let m := ((Finset.univ : Finset (Fin 10 → ZMod 2)).filter
          (fun x => F (x+u) ≠ F x)).card
        384 ≤ m ∧ m ≤ 640) := by
  intro h
  have hm : move ≠ 0 := fun e => (by decide : (1 : ZMod 2) ≠ 0) (congrFun e 2)
  have bad := (h 207532 (by decide) ⟨103766,rfl⟩ move hm).1
  exact (by decide : ¬ 384 ≤ 256) (le_trans bad small)
