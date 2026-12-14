import Conjectures.Goldbach.FcxBelow.Core
namespace Fcx

theorem pool_mem {x a r : ℕ} (hx : 0 < x) (ha : r ≤ a) (hr : 2 ≤ r) (hb : x^a ≤ B) :
    x^a ∈ pool r := by
  unfold pool
  by_cases h : x = 1
  · simp [h]
  have h2 : 2 ≤ x := by omega
  have ha' : a < 50 := by
    by_contra! he
    have ht := (Nat.pow_le_pow_right (show 0 < 2 by decide) he).trans
      ((Nat.pow_le_pow_left h2 a).trans hb)
    exact (by decide : ¬ 2^50 ≤ B) ht
  have lim : (List.range' 2 48).all (fun k => decide (B < (limit k + 1)^k)) = true := by
    decide +kernel
  have mem : a ∈ List.range' 2 48 := List.mem_range'.mpr ⟨a-2, by omega, by omega⟩
  have hl := of_decide_eq_true (List.all_eq_true.mp lim a mem)
  have hx' : x ≤ limit a := by
    by_contra! h'
    exact hl.not_ge ((Nat.pow_le_pow_left h' a).trans hb)
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range'.mpr ⟨a-r, by omega, by omega⟩, ?_⟩
  exact List.mem_map.mpr ⟨x,List.mem_range'.mpr ⟨x-2, by omega, by omega⟩,rfl⟩

theorem cg_true {x y : ℕ} (h : x.Coprime y) (n : ℕ) : cg n x y = true := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [cg]
    by_cases hy : y = 0
    · subst y
      simpa [Nat.Coprime] using h
    simp only [beq_iff_eq, ite_eq_right hy]
    apply ih
    unfold Nat.Coprime
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact h.symm

theorem nonpow_false (p x : ℕ) : nonpow p (x^p) = false := by
  unfold nonpow
  simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  set t := bisect p (x^p) 26 0
  rcases le_or_gt x t with h|h
  · simp [not_lt.mpr (Nat.pow_le_pow_left h p)]
  · simp [not_lt.mpr (Nat.pow_le_pow_left (show t+1 ≤ x from h) p)]

theorem scan_ok {p q z i k n : ℕ} {a b : Bool}
    (h : scan p q z a b k n = true) (hi : n.testBit i = true) :
    test p (yval q i) z a b = true := by
  induction k generalizing n with
  | zero =>
    simp [scan] at h
    simp [h] at hi
  | succ k ih =>
    have hn : n ≠ 0 := by intro he; simp [he] at hi
    simp only [scan, beq_iff_eq, ite_eq_right hn, Bool.and_eq_true] at h
    by_cases he : pick n 17 0 = i
    · exact he ▸ h.1
    apply ih h.2
    simp [Nat.testBit_xor, Nat.shiftLeft_eq, he, hi]

theorem powers_ok {p m d i n : ℕ} (hi : i < n) :
    (powers p m d n).testBit (i^p % m * d) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [powers,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · right; subst i; simp [Nat.shiftLeft_eq]
    exact .inl (ih h)

theorem build_ok {q m d pat i n a : ℕ} {minus : Bool} (hi : i < n)
    (hb : pat.testBit (((if minus then m - yval q i % m else yval q i % m) + a)*d) = true) :
    (build q m d pat minus n).testBit (a*d+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [build,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · right; subst n
      simp only [Nat.testBit_shiftLeft,Nat.le_add_left,decide_true,Bool.true_and,
        Nat.add_sub_cancel,Nat.testBit_shiftRight,← Nat.add_mul]
      exact hb
    exact .inl (ih h)

theorem double_ok {pow d m j : ℕ} (hj : j < m+m)
    (h : pow.testBit (j % m * d) = true) :
    (pow ||| (pow <<< (m*d))).testBit (j*d) = true := by
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hl : j < m
  · left; rwa [Nat.mod_eq_of_lt hl] at h
  right
  have hle := Nat.mul_le_mul_right d (le_of_not_gt hl)
  rw [Nat.testBit_shiftLeft,decide_eq_true hle,Bool.true_and,← Nat.sub_mul]
  rwa [Nat.mod_eq_sub_mod (le_of_not_gt hl),Nat.mod_eq_of_lt (by omega : j-m < m)] at h

theorem geom_succ (d k : ℕ) (hd : 0 < d) :
    (2^(d*(k+1))-1) / (2^d-1) = 2^d * ((2^(d*k)-1) / (2^d-1)) + 1 := by
  have hp : 0 < 2^d-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hh (j : ℕ) : 2^(d*(j+1))-1 = (2^(d*j)-1)*2^d+(2^d-1) := by
    rw [Nat.mul_succ,pow_add,Nat.sub_mul,Nat.one_mul]
    have h := Nat.mul_le_mul_right (2^d) (show 1 ≤ 2^(d*j) from Nat.two_pow_pos _)
    rw [Nat.one_mul] at h
    omega
  have dv : 2^d-1 ∣ 2^(d*k)-1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hh]; exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih _) dvd_rfl
  obtain ⟨x,hx⟩ := dv
  rw [hh,hx,Nat.mul_div_cancel_left _ hp,show (2^d-1)*x*2^d+(2^d-1) =
    (2^d-1)*(2^d*x+1) by ring,Nat.mul_div_cancel_left _ hp]

theorem repeat_ok {d block i k : ℕ} (hd : 0 < d) (hb : block < 2^d) (hi : i < d*k)
    (hit : block.testBit (i % d) = true) :
    (block * ((2^(d*k)-1) / (2^d-1))).testBit i = true := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [geom_succ d k hd,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm block,
      Nat.testBit_two_pow_mul_add _ hb]
    rw [Nat.mul_succ] at hi
    split
    next hl => rwa [Nat.mod_eq_of_lt hl] at hit
    next hl =>
      apply ih (by omega)
      rwa [← Nat.mod_eq_sub_mod (le_of_not_gt hl)]

def relation (a b : Bool) (X Y Z : ℕ) : Prop :=
  (a = false ∧ b = false ∧ X = Y+Z) ∨
  (a = true ∧ b = false ∧ X+Y = Z) ∨
  (a = false ∧ b = true ∧ X+Z = Y)

theorem sum_mod {X Y Z m : ℕ} (hm : 0 < m) (h : X + Y = Z) :
    (m - Y % m + Z % m) % m = X % m := by
  rw [Nat.add_mod_mod, ← h, Nat.add_comm X, ← Nat.add_assoc]
  conv_lhs => rw [Nat.add_comm _ X,Nat.add_mod, Nat.add_mod (m-Y % m) Y,
    Nat.mod_add_mod (m-Y % m) m (Y % m), Nat.sub_add_cancel (Nat.mod_lt Y hm).le, Nat.mod_self, Nat.add_zero,
    Nat.mod_mod]

theorem relation_mod {X Y Z m : ℕ} {a b : Bool} (hm : 0 < m) (h : relation a b X Y Z) :
    ((if a then m - Y % m else Y % m) + (if b then (m - Z % m) % m else Z % m)) % m = X % m := by
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact (Nat.add_mod Y Z m).symm.trans (by rw [h])
  · exact sum_mod hm h
  · simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_mod_mod]
    rw [Nat.add_comm]
    exact sum_mod hm h

theorem period_ok {q m i : ℕ} (_hm : 0 < m) (hi : i < width q) :
    let d := if q == 8 then 288 else m
    yval q (i % d) % m = yval q i % m := by
  by_cases he : q = 8
  · subst q
    change i < 288 at hi
    exact congrArg (fun j => yval 8 j % m) (Nat.mod_eq_of_lt hi)
  simp only [yval,beq_iff_eq,ite_eq_right he]
  rw [Nat.pow_mod (i % m + 1), Nat.mod_add_mod, ← Nat.pow_mod]

theorem stripe_ok {p q z m i x : ℕ} {a b : Bool} (hm : 0 < m)
    (hi : i < width q) (h : relation a b (x^p) (yval q i) z) :
    (stripe p q m z a b).testBit i = true := by
  let d := if q == 8 then 288 else m
  have hd : 0 < d := by unfold d; split <;> omega
  let t := if a then m - yval q (i % d) % m else yval q (i % d) % m
  let u := if b then (m - z % m) % m else z % m
  have ht : t ≤ m := by unfold t; split; exact Nat.sub_le _ _; exact (Nat.mod_lt _ hm).le
  have hu : u < m := by unfold u; split <;> exact Nat.mod_lt _ hm
  have hr : (t + u) % m = x^p % m := by
    unfold t u
    rw [period_ok hm hi]
    exact relation_mod hm h
  have hmtrx : (matrix p q m a).testBit (u*d + i % d) = true := by
    unfold matrix
    apply build_ok (Nat.mod_lt _ hd)
    apply double_ok (show t+u < m+m by omega)
    rw [hr,Nat.pow_mod]
    exact powers_ok (Nat.mod_lt _ hm)
  let block := (matrix p q m a >>> (u*d)) % (1 <<< d)
  have hb : block < 2^d := by
    unfold block; rw [Nat.shiftLeft_eq,Nat.one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hit : block.testBit (i % d) = true := by
    unfold block
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt _ hd),
      Bool.true_and,Nat.testBit_shiftRight]
    exact hmtrx
  change (if q == 8 then block else
    block * (((1 <<< (d * (width q / d + 1))) - 1) / ((1 <<< d) - 1))).testBit i = true
  split
  next he =>
    have he' : width q = d := by simp [d,width,he]
    rwa [Nat.mod_eq_of_lt (hi.trans_eq he')] at hit
  next =>
    simp only [Nat.shiftLeft_eq,Nat.one_mul]
    apply repeat_ok hd hb _ hit
    rw [Nat.mul_succ]
    have := Nat.mod_add_div (width q) d
    have := Nat.mod_lt (width q) hd
    omega

theorem sieve_ok {p q z i x : ℕ} {a b : Bool} (hi : i < width q)
    (h : relation a b (x^p) (yval q i) z) (ms : List ℕ) (hp : ∀ m ∈ ms, 0 < m) :
    (sieve p q z a b ms).testBit i = true := by
  induction ms with
  | nil => simp [sieve,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]
  | cons m ms ih =>
    rw [sieve,Nat.testBit_and, stripe_ok (hp m (by simp)) hi h, Bool.true_and]
    exact ih (fun k hk => hp k (by simp [hk]))

theorem run_join {p q : ℕ} {a b : Bool} {xs : List ℕ}
    (h : run p q a b (xs.take 2400) = true)
    (g : run p q a b (xs.drop 2400) = true) : run p q a b xs = true := by
  unfold run at *
  rw [← List.take_append_drop 2400 xs,List.all_append,h,g]; rfl

def bad (X Y Z : ℕ) : Prop :=
  (X = Y+Z ∧ good Y Z X = false) ∨ (Y = X+Z ∧ good X Z Y = false) ∨
    (Z = X+Y ∧ good X Y Z = false)
theorem good_comm (x y z : ℕ) : good x y z = good y x z := by
  unfold good; rw [min_comm x y,max_comm x y]

theorem bad_flip {X Y Z : ℕ} (h : bad X Y Z) : bad Y X Z := by
  unfold bad at *
  rw [Nat.add_comm Y X,good_comm Y X]
  tauto

theorem bad_rev {X Y Z : ℕ} (h : bad X Y Z) : bad X Z Y := by
  unfold bad at *
  rw [Nat.add_comm Z Y,good_comm Z Y]
  tauto

theorem bad_cop {X Y Z : ℕ} (h : bad X Y Z) (hc : X.Coprime Y) : X.Coprime Z := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · rw [Nat.coprime_add_self_left]
    rwa [Nat.coprime_self_add_left, Nat.coprime_comm] at hc
  · rwa [Nat.coprime_self_add_right] at hc
  · rwa [Nat.coprime_self_add_right]

theorem run_no {p q r x i z : ℕ} (hi : i < width q) (hz : z ∈ pool r)
    (hc : (yval q i).Coprime z) (hp : 0 < x^p) (_hy : 0 < yval q i) (_hz' : 0 < z)
    (hf : run p q false false (pool r) = true)
    (ht : run p q true false (pool r) = true)
    (hg : run p q false true (pool r) = true)
    (h : bad (x^p) (yval q i) z) : False := by
  have chk (a b : Bool) (hr : run p q a b (pool r) = true)
      (hm : relation a b (x^p) (yval q i) z) : test p (yval q i) z a b = true := by
    have hrow := List.all_eq_true.mp hr z hz
    have hpos : ∀ m ∈ mods p, 0 < m := by
      have hh : (mods p).all (fun k => decide (0 < k)) = true := by
        unfold mods; split <;> decide +kernel
      exact fun m hm => of_decide_eq_true (List.all_eq_true.mp hh m hm)
    exact scan_ok hrow (sieve_ok hi hm _ hpos)
  rcases h with ⟨h,hb⟩|⟨h,hb⟩|⟨h,hb⟩
  · have he := chk false false hf (.inl ⟨rfl,rfl,h⟩)
    simp only [test, Bool.or_self, Bool.false_eq_true,ite_false,cg_true hc,Bool.not_true,
      ← h,nonpow_false,hb] at he
  · have he := chk false true hg (.inr (.inr ⟨rfl,rfl,h.symm⟩))
    have hl : z < yval q i := by omega
    rw [good_comm] at hb
    simp [test,hl.ne',cg_true hc,max_eq_left hl.le,min_eq_right hl.le,
      show yval q i - z = x^p by omega,nonpow_false,hb] at he
  · have he := chk true false ht (.inr (.inl ⟨rfl,rfl,h.symm⟩))
    have hl : yval q i < z := by omega
    rw [good_comm] at hb
    simp [test,hl.ne,cg_true hc,max_eq_right hl.le,min_eq_left hl.le,
      show z - yval q i = x^p by omega,nonpow_false,hb] at he

theorem yval_mem {x a : ℕ} (hx : 0 < x) (ha : 3 ≤ a) (hb : x^a ≤ B) :
    ∃ i < width (min a 8), yval (min a 8) i = x^a := by
  by_cases he : 8 ≤ a
  · rw [min_eq_right he]
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp (pool_mem hx he (by decide) hb)
    have hsize : (pool 8).length = width 8 := by decide +kernel
    refine ⟨i,hi.trans_eq hsize,?_⟩
    simp [yval,List.getElem?_eq_getElem hi,h]
  rw [min_eq_left (by omega : a ≤ 8)]
  have lim : (List.range' 3 5).all (fun k => decide (B < (limit k + 1)^k)) = true := by
    decide +kernel
  have mem : a ∈ List.range' 3 5 := List.mem_range'.mpr ⟨a-3, by omega, by omega⟩
  have hl := of_decide_eq_true (List.all_eq_true.mp lim a mem)
  have hx' : x ≤ limit a := by
    by_contra! h'
    exact hl.not_ge ((Nat.pow_le_pow_left h' a).trans hb)
  refine ⟨x-1,?_,?_⟩
  · simp [width,show a ≠ 8 by omega]; omega
  · simp [yval,show a ≠ 8 by omega,Nat.sub_add_cancel hx]

def lower (p q : ℕ) := if p = 2 ∧ q = 3 then 7 else max 4 q
def verified (p q : ℕ) : Prop :=
  run p q false false (pool (lower p q)) = true ∧
  run p q true false (pool (lower p q)) = true ∧
  run p q false true (pool (lower p q)) = true

def suite : Prop := ∀ p q : ℕ, 2 ≤ p → p ≤ 3 → 3 ≤ q → q ≤ 8 → verified p q

theorem run_all (hs : suite) {p b c x y z : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (hb : 3 ≤ b) (hbc : b ≤ c) (hc : 4 ≤ c) (h7 : p = 2 → b = 3 → 7 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hy' : y^b ≤ B) (hz' : z^c ≤ B) (hcop : (y^b).Coprime (z^c))
    (h : bad (x^p) (y^b) (z^c)) : False := by
  have hl : lower p (min b 8) ≤ c := by
    unfold lower; split <;> omega
  have hl' : 2 ≤ lower p (min b 8) := by
    unfold lower; split <;> omega
  obtain ⟨i,hi,hei⟩ := yval_mem hy hb hy'
  obtain ⟨hf,ht,hg⟩ := hs p (min b 8) hp hp' (by omega) (by omega)
  exact run_no hi (pool_mem hz hl hl' hz') (by rwa [hei]) (Nat.pow_pos hx)
    (by rw [hei]; exact Nat.pow_pos hy) (Nat.pow_pos hz) hf ht hg (by rwa [hei])
