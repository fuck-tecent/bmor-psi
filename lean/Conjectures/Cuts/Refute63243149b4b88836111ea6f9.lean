import Mathlib

namespace GibbsBound
abbrev I := Fin 16
abbrev E := Equiv.Perm I
def N : ℕ := 7348904
def S : ℕ := 1000000000000000000000000
def dig (r x i : ℕ) := x / r ^ i % r
def every (h : ℕ → Bool) : ℕ → Bool
 | 0 => true
 | t+1 => every h t && h t

theorem each {h : ℕ → Bool} {t : ℕ} (e : every h t = true) (i : ℕ) (hi : i < t) : h i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [every, Bool.and_eq_true] at e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact h' ▸ e.2
    · exact ih e.1 h'

def block (l : ℕ) : ℕ → ℕ
 | 0 => l+1
 | t+1 => block l t * block (l + 2^t) t

theorem divBlock (m l t : ℕ) (h : l < m) (k : m ≤ l + 2^t) : m ∣ block l t := by
  induction t generalizing l with
  | zero => simp only [pow_zero] at k; rw [block, show l+1 = m by omega]
  | succ t ih =>
    rw [block]
    rw [pow_succ] at k
    by_cases hm : m ≤ l + 2^t
    · exact dvd_mul_of_dvd_left (ih l h hm) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def depth (p : ℕ) := if p < 9 then 1 else if p < 64 then 3 else if p < 4096 then 6 else 12
def primeB (p : ℕ) := (2 ≤ p && p < (2^depth p+1)*(2^depth p+1) && Nat.gcd p (block 0 (depth p)) == 1)

theorem primeOk {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hsq hd
  have hs : p.sqrt < 2^depth p + 1 := Nat.sqrt_lt.mpr h.1.2
  have hh := Nat.dvd_gcd hd (divBlock m 0 (depth p) (by omega) (by omega))
  rw [h.2] at hh
  have := Nat.le_of_dvd Nat.one_pos hh
  omega

def bad (p r : ℕ) := (2 ≤ r && r < p && p % r == 0)
theorem badOk {p r : ℕ} (h : bad p r = true) : ¬ p.Prime := by
  simp only [bad, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2) h.1.1 h.1.2

def cell (w p : ℕ) : List ℕ → Bool
 | [] => Nat.ble w (p*S)
 | r::rs => (p == 1 || bad p r || bad (N-p) r) && cell w (p+512) rs

theorem cellOk {w p : ℕ} {rs : List ℕ} (h : cell w p rs = true)
    (t : ℕ) (hp : (p+512*t).Prime) (hq : (N-(p+512*t)).Prime) : w ≤ (p+512*t)*S := by
  induction rs generalizing p t with
  | nil =>
    rw [cell, Nat.ble_eq] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  | cons r rs ih =>
    rw [cell, Bool.and_eq_true] at h
    cases t with
    | zero =>
      simp only [mul_zero, Nat.add_zero] at hp hq
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h.1 with (he|he)|he
      · have := hp.two_le; omega
      · exact (badOk he hp).elim
      · exact (badOk he hq).elim
    | succ t =>
      rw [show p+512*(t+1) = p+512+512*t by omega] at hp hq ⊢
      exact ih h.2 t hp hq
def u := (dig 1000000000000000000 980257321586216000237746572586170001666150446917605000176778470641839002179508230934532000421734612259334000783620366823819000413592070364034001159497143731987000263776007837504001006349340472460000102100670251154000147001538359210000586294008277282000028390548472076000017836588442226)
def v := (dig 1000000000000000000 3655162701770000002148602379413000009321027693079000003644928943208000002756126320028000004689584963169000000391771338516000006849744477707000000647694566613000002245748583288000002713769354404000001922214882126000000392451730478000004862105949066000006297705964301000000659857040154)
def f := (dig 16 17592957456954232035)
def fi := (dig 16 17411679875405581635)
def g := (dig 16 11873227600536080355)
def gi := (dig 16 2426718474934815555)
def a := (dig 20000 117408493412435547342273853597256525761359176739302880776854801220007)
def b := (dig 20000 150635245246301788282305853597256525761326536739302880776857201220007)
def B : ℕ := 15616518539628328748315165162848827703012428001
def row0 : List (List ℕ) := [[1],[7],[3],[],[3],[3],[11],[],[3],[],[3],[3],[5],[3],[3],[7]]
def row1 : List (List ℕ) := [[],[5],[107],[],[3],[13],[3],[],[7],[],[3],[5],[3],[3],[],[3]]
def row2 : List (List ℕ) := [[5],[73,3,3,7,3,37,43,3],[3,7,151,3,29,11],[3],[7,3,3],[3,3,7],[7,19,3],[5],[3,3,5,3,3,19,3,5],[3],[5,3,3,2473,3,5],[3,3,11],[3,1609,3,5],[7,3,5,7,3,11,13,3,53,37,3],[3,5,23],[5,11,3,7]]
def row3 : List (List ℕ) := [[],[3,13],[3,53],[],[3],[3],[5],[],[3,5],[],[3,17],[7],[11],[3,5,31],[5],[17]]
def row4 : List (List ℕ) := [[],[3],[7],[],[3],[5],[3],[],[5,3],[],[3],[23],[3],[5,23],[7],[3]]
def row5 : List (List ℕ) := [[7],[103,3,3,5,3,7,5,3,3,13,3,5,7],[3,3,29,3,3,5,3,23,47,3],[3],[13,3,3,5],[3,3,5,3,7],[3,5,3,3,23],[5],[3,13,11,3,5,7,3,3,7,3,3,37,3,3],[3],[1321,3,5,17,3,3,103,3,7],[3,5,17,3,23,13],[5,17,3,3,7,3,3],[11,3,7,47,3,41,5,3,3,5,3,11,13,3,5,11,3,17],[3,3,13,3],[3,19,3,11,5,3,13]]
def row6 : List (List ℕ) := [[],[3,7,23],[3,5,3],[],[3],[7,5],[5],[],[11,7,3,5],[],[3,5],[5],[7,3],[3,17,11,3,3],[13],[37,3]]
def row7 : List (List ℕ) := [[3,11],[3,5,3,41,5,3,3,37,3,5,13,3,23,37],[5,3,7,5,3,3,929,3,5,7,3],[3],[3,5,3,29],[5,3,3,7,3,5],[3,7,13,3,5],[3],[7,3,5,37,3,3,11,3,3,13,3,7,5,3,31,89],[3],[5,31,3,13,131,3,31,7,3,23,5],[13,3,31,29,3,7],[3,3,19,3,3,53,3,3],[3,7,3,3,11,3,3,5,3,43,41,3,5,13,3,7,419,3,3,17,3],[11,3,3,5,3],[3,13,5,3,7,5,3,11]]
def row8 : List (List ℕ) := [[3],[7,3,3,5,3],[3,3,5,3],[],[5,3],[3,19],[3,11],[],[3,5,907,3,11],[],[11,3,3,7],[3,7],[3,13,3],[7,3,3,17,3,3,5],[3,3],[7,17,3]]
def row9 : List (List ℕ) := [[17],[3,11,5,3,3,11,3,5,41,3],[3,5,3,31,7,3,5],[5],[3,3,107],[13,127,3,5],[7,3,5],[3],[5,19,3,7,13,3,11,5,3,17],[],[3,3,31,3,3,19,3],[3,13,3,3],[47,3,7,43,3],[3,3,13,3,17,5,3,7,11,3,5,19,3,3],[3,5,3],[11,3,17,5,3]]
def row10 : List (List ℕ) := [[],[17,5,3,11,17],[5,3,19,11],[],[7],[17,3],[3,5],[],[823,3,3,31,3],[],[11,113,3,3],[7,3],[3,3,37],[3,5,3,7,5,3,13],[5,3],[3,3,5]]
def row11 : List (List ℕ) := [[3,5,3],[5,3,7,31,3,5,23,3,3,7,3,3,67,3,3,5,3,3,17,3,5,29,3,7,47,3,79],[3,11,73,3,5,11,3,7,61,3,3,53,3,3,5,3,83,13,3,5],[3],[19,3,5,7,3,23,7,3],[3,5,19,3,3,37,3,3,7,3,3],[5,47,3,3,19,3,7,11,3],[7,3,13],[3,3,7,3,3,29,3,59,5,3,11,17,3,5,11,3,7,43,3,23,103,3,3,5,3,13,7,3,5],[7],[149,3,11,23,3,7,5,3,41,17,3,5,7,3,3,7,3,29,43,3],[3,3,5,3,3,5,3,37,17,3,5],[13,7,3,3,5,3,3,17,3,5,23,3,3,13,3],[5,3,23,5,3,3,7,3,5,7,3,3,11,3,3,5,3,31,5,3,7,67,3,5,53,3,3,7,3,3,5,3,3,5,3,29,13,3,5],[3,19,5,3,7,17,3,5,11],[3,5,3,19,11,3,5,97,3,7,13,3,61,5,3]]
def row12 : List (List ℕ) := [[],[3,29],[3],[],[],[5],[],[],[3,11],[],[3],[11],[5],[3,13,5],[],[5]]
def row13 : List (List ℕ) := [[3,3],[3,7,3,5,7,3,3,17,3,11,29,3,3,5,3,7,79,3,5,73],[263,3,5,19,3,11,7,3,3,47,3,3,5,3,3],[3],[5,11,3,37,17,3],[7,3,3,13,3,29,5,3],[3,3,17,3,3,7,3],[3,23],[13,3,31,11,3,41,5,3,7,71,3,5,1999,3,11,7,3,3,5,3,13,5],[3],[19,13,3,3,5,3,11,7,3,5,11,3,3,41,3],[5,3,7,5,3,3,11,3,5],[3,3,5,3,19,29,3,5,13,3,67],[3,5,3,3,47,3,5,1103,3,3,1171,3,7,31,3,3,5,3,13,7,3,5,23,3,29,17,3,11,5,3],[5,3,13,7,3,5,7],[3,7,19,3,5,31,3,29,7,3,19,5]]
def row14 : List (List ℕ) := [[],[11,3,5],[3,5],[],[],[3],[3],[],[3,3,5],[],[7,3],[3],[11],[5,3,3,997],[3],[3]]
def row15 : List (List ℕ) := [[13],[3,5,11,3,3,17,3,7,19,3,13,5],[5,7,3,43,17,3,3,13,3],[],[3,7,17],[3,17,3,3,5],[17,3,37,5],[3],[7,5,3,19,5,3,43,7,3,5,41,3,29],[],[3,3,5,3,3,223,3,5],[3,5,3,3,7],[5,3,11,13,3,5],[3,3,11,3,5,19,3,3,991,3,17,7,3,13,5,3,3],[3,43,3,5],[7,3,5,23,3,37]]
def row (i : ℕ) (rs : List (List ℕ)) :=
  every (fun j => cell (u i * v j) (32*i+2*j+1) (rs[j]?.getD []) &&
    Nat.ble (u i * v j) (N*S)) 16
theorem chk0 : row 0 row0 = true := by rfl
theorem chk1 : row 1 row1 = true := by rfl
theorem chk2 : row 2 row2 = true := by rfl
theorem chk3 : row 3 row3 = true := by rfl
theorem chk4 : row 4 row4 = true := by rfl
theorem chk5 : row 5 row5 = true := by rfl
theorem chk6 : row 6 row6 = true := by rfl
theorem chk7 : row 7 row7 = true := by rfl
theorem chk8 : row 8 row8 = true := by rfl
theorem chk9 : row 9 row9 = true := by rfl
theorem chk10 : row 10 row10 = true := by rfl
theorem chk11 : row 11 row11 = true := by rfl
theorem chk12 : row 12 row12 = true := by rfl
theorem chk13 : row 13 row13 = true := by rfl
theorem chk14 : row 14 row14 = true := by rfl
theorem chk15 : row 15 row15 = true := by rfl
theorem allRows (i : I) : ∃ rs, row i.val rs = true := by
  fin_cases i
  · exact ⟨_, chk0⟩
  · exact ⟨_, chk1⟩
  · exact ⟨_, chk2⟩
  · exact ⟨_, chk3⟩
  · exact ⟨_, chk4⟩
  · exact ⟨_, chk5⟩
  · exact ⟨_, chk6⟩
  · exact ⟨_, chk7⟩
  · exact ⟨_, chk8⟩
  · exact ⟨_, chk9⟩
  · exact ⟨_, chk10⟩
  · exact ⟨_, chk11⟩
  · exact ⟨_, chk12⟩
  · exact ⟨_, chk13⟩
  · exact ⟨_, chk14⟩
  · exact ⟨_, chk15⟩

def P := (Finset.Ico 3 N).filter Nat.Prime
def C := P.filter (fun p => N-p ∈ P)
def X (i j : I) := insert N (C.filter (fun p => p/2/16 % 16=i.val ∧ p/2 % 16=j.val))
def M (i j : I) := (X i j).min' ⟨N, Finset.mem_insert_self _ _⟩

theorem lower (i j : I) : u i.val * v j.val ≤ M i j * S := by
  obtain ⟨rs, hr⟩ := allRows i
  have hh := (Bool.and_eq_true _ _).mp (each (h := fun y => cell (u i.val * v y)
    (32*i.val+2*y+1) (rs[y]?.getD []) && Nat.ble (u i.val * v y) (N*S)) hr j.val j.isLt)
  have hm : M i j ∈ X i j := Finset.min'_mem _ _
  generalize M i j = p at hm ⊢
  simp only [X, C, P, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico] at hm
  rcases hm with rfl | ⟨⟨⟨hp,hq⟩,⟨_,hz⟩⟩,hi,hj⟩
  · exact Nat.ble_eq.mp hh.2
  obtain ⟨r,hr'⟩ := hq.odd_of_ne_two (by omega)
  have he : 32*i.val+2*j.val+1+512*(p/512) = p := by omega
  have hc := cellOk hh.1 (p/512)
  rw [he] at hc
  exact hc hq hz

def muls (x : ℕ → ℕ) : ℕ → ℕ
 | 0 => 1
 | t+1 => muls x t * x t

theorem prodEq (x : ℕ → ℕ) : (∏ i : I, x i.val) = muls x 16 := by
  rw [Fin.prod_univ_eq_prod_range]
  suffices ∀ t, ∏ i ∈ Finset.range t, x i = muls x t from this 16
  intro t
  induction t with
  | zero => simp [muls]
  | succ t ih => rw [Finset.prod_range_succ, ih, muls]

def cost (e : E) := ∏ i : I, M i (e i)
theorem dualNum : Nat.ble (59999999 * B * S^16) (60000000 * (muls u 16 * muls v 16)) = true := by rfl

theorem dual (e : E) : 59999999 * B ≤ 60000000 * cost e := by
  have h := Finset.prod_le_prod (s := Finset.univ) (fun (i : I) _ => lower i (e i))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp e (fun i => v i.val),
    prodEq, prodEq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S^16 by unfold S; positivity)
  rw [mul_assoc 60000000]
  exact (Nat.ble_eq.mp dualNum).trans (Nat.mul_le_mul_left _ h)

def idx (x : ℕ → ℕ) (i : I) : I := ⟨x i.val % 16, Nat.mod_lt _ (by norm_num)⟩
def invB (x y : ℕ → ℕ) := every (fun i => y (x i % 16) % 16 == i) 16
theorem invOk {x y : ℕ → ℕ} (h : invB x y = true) : Function.LeftInverse (idx y) (idx x) := by
  intro i
  apply Fin.ext
  exact eq_of_beq (each (h := fun t => y (x t % 16) % 16 == t) h i.val i.isLt)

def F : E := ⟨idx f, idx fi, invOk (by rfl), invOk (by rfl)⟩
def G : E := ⟨idx g, idx gi, invOk (by rfl), invOk (by rfl)⟩
theorem diff : F ≠ G := by
  intro h
  have hh : (12 : ℕ) = 15 := congrArg (fun x : E => (x 2).val) h
  omega

def good (e : E) (x : ℕ → ℕ) (i : ℕ) :=
  let p := x i
  (3 ≤ p && p < N && 3 ≤ N-p && N-p < N && primeB p && primeB (N-p) &&
    p/2/16 % 16 == i && p/2 % 16 == (e ⟨i % 16, Nat.mod_lt _ (by norm_num)⟩).val)

theorem goodF : every (good F a) 16 = true := by rfl
theorem goodG : every (good G b) 16 = true := by rfl

def A := (Finset.univ : Finset E).filter (fun e => ∀ i, M i (e i) < N)
theorem primal (e : E) (x : ℕ → ℕ) (h : every (good e x) 16 = true)
    (hs : Nat.ble (muls x 16) B = true) : e ∈ A ∧ cost e ≤ B := by
  have hh (i : I) : M i (e i) ≤ x i.val ∧ x i.val < N := by
    have ht := each h i.val i.isLt
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨hp,hl⟩,hq⟩,hn⟩,ha⟩,hb⟩,hi⟩,hj⟩
    rw [show (⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩ : I) = i from
      Fin.ext (Nat.mod_eq_of_lt i.isLt)] at hj
    refine ⟨Finset.min'_le _ _ ?_, hl⟩
    simp only [X, C, P, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    exact .inr ⟨⟨⟨⟨hp,hl⟩,primeOk ha⟩,⟨hq,hn⟩,primeOk hb⟩,hi,hj⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (hh i).1.trans_lt (hh i).2⟩, ?_⟩
  have hu := Nat.ble_eq.mp hs
  rw [← prodEq] at hu
  exact le_trans (Finset.prod_le_prod (fun i _ => (hh i).1)) hu

theorem ratio (t : ℕ) (ht : t ≤ 150000000) :
    (1:ℚ) ≤ 22 * (59999999/60000000:ℚ)^t := by
  have hh := one_add_mul_le_pow (show (-2:ℚ) ≤ -1/60000000 by norm_num) 15000000
  rw [show (1:ℚ) + -1/60000000 = 59999999/60000000 by norm_num,
    show (1:ℚ) + (↑(15000000:ℕ):ℚ) * (-1/60000000) = 3/4 by norm_num] at hh
  have hs := pow_le_pow_left₀ (by norm_num) hh 10
  rw [← pow_mul] at hs
  have hp := pow_le_pow_of_le_one (show (0:ℚ) ≤ 59999999/60000000 by norm_num)
    (by norm_num) ht
  change (3/4:ℚ)^10 ≤ (59999999/60000000:ℚ)^150000000 at hs
  exact le_trans (show (1:ℚ) ≤ 22 * (3/4:ℚ)^10 by norm_num)
    (mul_le_mul_of_nonneg_left (hs.trans hp) (by norm_num))

theorem compareW (x y t : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : 59999999*y ≤ 60000000*x) (ht : t ≤ 150000000) :
    (1:ℚ)/(x:ℚ)^t ≤ 22 * (1/(y:ℚ)^t) := by
  have hr : (59999999/60000000:ℚ)*y ≤ x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm (x:ℚ)]
    exact_mod_cast h
  have hh := pow_le_pow_left₀ (by positivity) hr t
  rw [mul_pow] at hh
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_one]
  calc
    _ ≤ (22 * (59999999/60000000:ℚ)^t) * (y:ℚ)^t :=
      mul_le_mul_of_nonneg_right (ratio t ht) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem costPos (e : E) : 0 < cost e := by
  have h := dual e
  have hb : 0 < B := by unfold B; norm_num
  omega

def W (t : ℕ) (e : E) := (1:ℚ)/(cost e : ℚ)^t

theorem fail (t : ℕ) (ht : t ≤ 150000000) (e : E) (he : e ∈ A) :
    23 * W t e ≤ 22 * ∑ r ∈ A, W t r := by
  have hf := primal F a goodF (by rfl)
  have hg := primal G b goodG (by rfl)
  have hw : ∃ r ∈ A, e ≠ r ∧ cost r ≤ B := by
    by_cases h : e = F
    · exact ⟨G, hg.1, h.symm ▸ diff, hg.2⟩
    · exact ⟨F, hf.1, h, hf.2⟩
  obtain ⟨r,hr,hn,hl⟩ := hw
  have hsub : ({e,r} : Finset E) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he
    · exact hr
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := W t) hsub
    (fun i _ _ => by unfold W; positivity)
  rw [Finset.sum_pair hn] at hs
  have hc : W t e ≤ 22 * W t r := compareW _ _ _ (costPos e) (costPos r)
    ((Nat.mul_le_mul_left _ hl).trans (dual e)) ht
  linarith only [hc, hs]

end GibbsBound

open GibbsBound

theorem Conjectures.Cuts.Refute63243149b4b88836111ea6f9 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let d := 2^(Nat.log 2 k)
      let X := fun i j : Fin d =>
        insert n (C.filter (fun p => p/2/d % d=i.val ∧ p/2 % d=j.val))
      let M := fun i j : Fin d => (X i j).min' ⟨n, Finset.mem_insert_self _ _⟩
      let A := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter
        (fun f => ∀ i : Fin d, M i (f i) < n)
      let Z := fun f : Equiv.Perm (Fin d) =>
        (1:ℚ)/((∏ i : Fin d, M i (f i) : ℕ):ℚ)^(k^6)
      ∃ f ∈ A, (k-1:ℚ)*(∑ g ∈ A, Z g) < (k:ℚ)*Z f) := by
  intro h
  have hN : 65536 ≤ N := by unfold N; norm_num
  have he : Even N := ⟨3674452, by unfold N; norm_num⟩
  have hk : Nat.log 2 N + 1 = 23 := by
    rw [show Nat.log 2 N = 22 from Nat.log_eq_of_pow_le_of_lt_pow
      (by unfold N; norm_num) (by unfold N; norm_num)]
  have hd : 2 ^ Nat.log 2 23 = (16:ℕ) := by
    rw [show Nat.log 2 23 = 4 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
    norm_num
  specialize h N hN he
  dsimp only at h
  rw [hk, hd] at h
  change ∃ e ∈ A, ((↑(23:ℕ):ℚ)-1)*(∑ r ∈ A, W (23^6) r) <
    (↑(23:ℕ):ℚ) * W (23^6) e at h
  obtain ⟨e,ha,hw⟩ := h
  rw [show (↑(23:ℕ):ℚ) = 23 by norm_num, show (23:ℚ)-1 = 22 by norm_num] at hw
  exact (not_lt_of_ge (fail (23^6) (by norm_num) e ha)) hw
