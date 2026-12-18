namespace KTen
namespace Gate
def rep (d n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul n d)) 1) (Nat.sub (Nat.shiftLeft 1 d) 1)
def packD (d : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x w => Nat.add x (Nat.shiftLeft w d)) 0
def swar (low v : Nat) : Nat :=
  let hi := Nat.shiftLeft low 35
  let g := Nat.land hi (Nat.lor v (Nat.sub (Nat.lor v hi) low))
  let t := Nat.land g (Nat.shiftRight g 36)
  Nat.land t (Nat.shiftRight t 72)
def outer (mx my x y j : Nat) : Nat :=
  let left := Nat.mul (Nat.land mx (Nat.shiftRight x j)) 63
  let right := Nat.mul (Nat.land my (Nat.shiftRight y (6*j))) 1090785345
  Nat.land left right
def times (nx ny x y : Nat) : Nat :=
  let mx := rep 6 (24*nx*ny)
  let my := Nat.mul (rep 36 (4*nx*ny)) 63
  Nat.lor (outer mx my x y 0) (Nat.lor (outer mx my x y 1) (Nat.lor (outer mx my x y 2) (Nat.lor (outer mx my x y 3) (Nat.lor (outer mx my x y 4) (outer mx my x y 5)))))
def prepare (xs ys : List Nat) : Nat :=
  let nx := xs.length
  let ny := ys.length
  let x := Nat.mul (packD 144 xs) (rep (144*nx) ny)
  let y := Nat.mul (packD (144*nx) ys) (rep 144 nx)
  times nx ny x y

theorem rep_eq (d n : Nat) : rep d n = (2^(n*d)-1) / (2^d - 1) := by
  unfold rep
  simp [Nat.shiftLeft_eq]
  rfl

theorem rep_zero (d : Nat) : rep d 0 = 0 := by simp [rep_eq]

theorem rep_succ (d n : Nat) (hd : 0 < d) : rep d (n+1) = 2^d * rep d n + 1 := by
  have h : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  suffices hf : rep d (n+1) * (2^d-1) = 2^((n+1)*d)-1 ∧
      rep d (n+1) = 2^d * rep d n + 1 from hf.2
  induction n with
  | zero =>
    rw [rep_zero,rep_eq,Nat.one_mul,Nat.div_self (by omega)]
    simp
  | succ n ih =>
    have ht : (2^d * rep d (n+1) + 1) * (2^d-1) = 2^((n+1+1)*d)-1 := by
      rw [Nat.add_mul, Nat.mul_assoc, ih.1, Nat.one_mul, Nat.succ_mul (n+1), Nat.pow_add,
        Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^d) (2^((n+1)*d))]
      have hp := Nat.two_pow_pos ((n+1)*d)
      have hl := Nat.mul_le_mul_right (2^d) hp
      rw [Nat.one_mul] at hl
      omega
    have hq : rep d (n+1+1) = 2^d * rep d (n+1) + 1 := by
      rw [rep_eq]
      exact Nat.div_eq_of_eq_mul_left (by omega) ht.symm
    exact ⟨by rw [hq,ht], hq⟩

theorem bit_mulrep (d n x : Nat) (hx : x < 2^d) (j r : Nat)
    (hj : j < n) (hr : r < d) :
    (x * rep d n).testBit (j*d+r) = x.testBit r := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [rep_succ d n (by omega), Nat.mul_add, Nat.mul_one, Nat.mul_left_comm,
       Nat.testBit_two_pow_mul_add _ hx]
    cases j with
    | zero => simp [hr]
    | succ j =>
      rw [Nat.succ_mul,ite_eq_right (by omega), show j*d + d + r - d = j*d+r by omega]
      exact ih j (by omega)

theorem mulrep_lt (d n x : Nat) (hd : 0 < d) (hx : x < 2^d) : x * rep d n < 2^(n*d) := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih =>
    rw [rep_succ d n hd, Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,Nat.succ_mul,
      Nat.pow_add,Nat.mul_comm (2^(n*d))]
    have h := Nat.mul_le_mul_left (2^d) ih
    rw [Nat.mul_succ] at h
    omega

theorem pack_lt (d : Nat) {xs : List Nat} (hx : ∀ x ∈ xs, x < 2^d) :
    packD d xs < 2^(xs.length*d) := by
  induction xs with
  | nil => simp [packD]
  | cons x xs ih =>
    have hi := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have h := Nat.mul_le_mul_left (2^d) hi
    rw [Nat.mul_succ] at h
    have h0 := hx x (by simp)
    change x + (packD d xs <<< d) < _
    rw [Nat.shiftLeft_eq,List.length_cons,Nat.succ_mul,Nat.pow_add,
      Nat.mul_comm (packD d xs), Nat.mul_comm (2 ^ (xs.length*d))]
    omega

theorem pack_bit (d : Nat) {xs : List Nat} (hx : ∀ x ∈ xs, x < 2^d)
    {x i : Nat} (hi : xs[i]? = some x) (r : Nat) (hr : r < d) :
    (packD d xs).testBit (i*d+r) = x.testBit r := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    have h0 := hx y (by simp)
    change (y + (packD d ys <<< d)).testBit _ = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm y,Nat.testBit_two_pow_mul_add _ h0]
    cases i with
    | zero => simp at hi; simp [hi,hr]
    | succ i =>
      rw [Nat.succ_mul,ite_eq_right (by omega), show i*d + d + r - d = i*d+r by omega]
      exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (by simpa using hi)

theorem pack_scale (d m : Nat) (xs : List Nat) :
    packD d xs * m = packD d (xs.map (fun x => x*m)) := by
  induction xs with
  | nil => simp [packD]
  | cons x xs ih =>
    simp only [packD,List.foldr_cons,List.map_cons, Nat.shiftLeft_eq', Nat.add_eq,
      Nat.shiftLeft_eq,Nat.add_mul] at *
    rw [Nat.mul_right_comm, ih]

theorem left_bits {xs ys : List Nat} (hx : ∀ x ∈ xs, x < 2^144)
    {x i j : Nat} (h : xs[i]? = some x) (hj : j < ys.length) (r : Nat) (hr : r < 144) :
    (packD 144 xs * rep (144*xs.length) ys.length).testBit ((j*xs.length+i)*144+r) = x.testBit r := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
  have h' := pack_lt _ hx
  rw [Nat.mul_comm 144 xs.length, Nat.add_mul,Nat.mul_assoc j,Nat.add_assoc,
    bit_mulrep _ _ _ h' _ _ hj (by
      have hle := Nat.mul_le_mul_right 144 hi
      omega)]
  exact pack_bit _ hx h _ hr

theorem right_bits {xs ys : List Nat} (hy : ∀ y ∈ ys, y < 2^144)
    {y i j : Nat} (h : ys[j]? = some y) (hi : i < xs.length) (r : Nat) (hr : r < 144) :
    (packD (144*xs.length) ys * rep 144 xs.length).testBit ((j*xs.length+i)*144+r) = y.testBit r := by
  rw [pack_scale,Nat.mul_comm 144 xs.length,Nat.add_mul,Nat.mul_assoc j,Nat.add_assoc]
  let f : Nat → Nat := fun t => t * rep 144 xs.length
  have hm : (ys.map f)[j]? = some (f y) := by simp [h]
  have hb : ∀ w ∈ ys.map f, w < 2^(xs.length*144) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact mulrep_lt _ _ _ (by decide) (hy _ hv)
  have hle := Nat.mul_le_mul_right 144 hi
  rw [pack_bit _ hb hm _ (by omega)]
  exact bit_mulrep _ _ _ (hy _ (List.mem_of_getElem? h)) _ _ hi hr

theorem split_and (d a b x y : Nat) (hx : x < 2^d) (hy : y < 2^d) :
    (2^d*a+x) &&& (2^d*b+y) = 2^d * (a &&& b) + (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx,Nat.testBit_two_pow_mul_add _ hy,
     Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow x hy)]
  split <;> simp

theorem split_or (d a b x y : Nat) (hx : x < 2^d) (hy : y < 2^d) :
    (2^d*a+x) ||| (2^d*b+y) = 2^d * (a ||| b) + (x ||| y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hx,Nat.testBit_two_pow_mul_add _ hy,
     Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow hx hy)]
  split <;> simp

theorem mult_gate (d n j r mask m x s : Nat) (hj : j < n) (hr : r < d)
    (hm : mask < 2^d) (hp : mask * m < 2^d)
    (hg : ∀ y : Nat, y < 2^d → y.testBit s = true → ((mask &&& y) * m).testBit r = true)
    (hs : s < d)
    (hx : x.testBit (j*d+s) = true) :
    (((mask * rep d n) &&& x) * m).testBit (j*d+r) = true := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    let a := x / 2^d
    let y := Nat.mod x (2^d)
    have he : x = 2^d*a + y := (Nat.div_add_mod _ _).symm
    have hy : y < 2^d := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hp' : (mask &&& y) * m < 2^d :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ Nat.and_le_left) hp
    rw [rep_succ d n (by omega),Nat.mul_add mask,Nat.mul_one,Nat.mul_left_comm mask,he,
        split_and _ _ _ _ _ hm hy,Nat.add_mul,Nat.mul_assoc (2^d),
        Nat.testBit_two_pow_mul_add _ hp']
    rw [he, Nat.testBit_two_pow_mul_add _ hy] at hx
    cases j with
    | zero =>
      simp [hs] at hx
      simp only [Nat.zero_mul,Nat.zero_add,hr,ite_true]
      exact hg y hy hx
    | succ j =>
      rw [Nat.succ_mul, ite_eq_right (by omega), show j*d+d+s-d = j*d+s by omega] at hx
      rw [Nat.succ_mul, ite_eq_right (by omega), show j*d+d+r-d = j*d+r by omega]
      exact ih j a (by omega) hx

theorem spread_col (n q k x : Nat) (hq : q < n) (hk : k < 6)
    (hx : x.testBit (q*6) = true) :
    ((rep 6 n &&& x) * 63).testBit (q*6+k) = true := by
  rw [← Nat.one_mul (rep 6 n)]
  apply mult_gate 6 n q k 1 63 x 0 hq hk (by decide) (by decide) _ (by decide) (by simpa)
  intro y _ hy
  have h : 1 &&& y = 1 := by simpa [Nat.testBit_zero] using hy
  rw [h,Nat.one_mul,show (63 : Nat) = 2^6-1 by decide,Nat.testBit_two_pow_sub_one]
  simp [hk]

theorem spread_row (n q i k x : Nat) (hq : q < n) (hi : i < 6) (hk : k < 6)
    (hx : x.testBit (q*36+k) = true) :
    (((rep 36 n * 63) &&& x) * 1090785345).testBit (q*36+(i*6+k)) = true := by
  rw [Nat.mul_comm (rep 36 n)]
  apply mult_gate 36 n q (i*6+k) 63 1090785345 x k hq (by omega) (by decide)
    (by decide) _ (by omega) hx
  intro y _ hy
  rw [Nat.and_comm,show 63 = (2:Nat)^6-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    show 1090785345 = rep 6 6 by decide,
    bit_mulrep _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) _ _ hi hk,
    Nat.testBit_mod_two_pow]
  simp [hy, hk]

theorem outer_mem (nx ny p x y i j k : Nat) (hp : p < 4*nx*ny) (hi : i < 6)
    (_hj : j < 6) (hk : k < 6)
    (hx : x.testBit (p*36+(i*6+j)) = true)
    (hy : y.testBit (p*36+(j*6+k)) = true) :
    (outer (rep 6 (24*nx*ny)) (rep 36 (4*nx*ny)*63) x y j).testBit
      (p*36+(i*6+k)) = true := by
  have hc : p*6+i < 24*nx*ny := by
    rw [Nat.mul_assoc] at hp
    rw [Nat.mul_assoc]
    omega
  have h1 : (x >>> j).testBit ((p*6+i)*6) = true := by
    rw [Nat.testBit_shiftRight,show j + (p*6+i)*6 = p*36+(i*6+j) by omega]
    exact hx
  have h2 : (y >>> (6*j)).testBit (p*36+k) = true := by
    rw [Nat.testBit_shiftRight,show 6*j+(p*36+k) = p*36+(j*6+k) by omega]
    exact hy
  have hL := spread_col _ _ _ _ hc hk h1
  have hR := spread_row _ _ _ _ _ hp hi hk h2
  rw [show (p*6+i)*6+k = p*36+(i*6+k) by omega] at hL
  change Nat.testBit (Nat.land _ _) _ = true
  rw [Nat.land_eq, Nat.testBit_and]
  exact Bool.and_eq_true_iff.mpr ⟨hL,hR⟩

theorem times_mem (nx ny p x y i j k : Nat) (hp : p < 4*nx*ny) (hi : i < 6)
    (hj : j < 6) (hk : k < 6)
    (hx : x.testBit (p*36+(i*6+j)) = true)
    (hy : y.testBit (p*36+(j*6+k)) = true) :
    (times nx ny x y).testBit (p*36+(i*6+k)) = true := by
  have h := outer_mem nx ny p x y i j k hp hi hj hk hx hy
  have jj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases jj with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [times,Nat.lor_eq,Nat.mul_eq,Nat.testBit_or,h,Bool.true_or,Bool.or_true]

def marks (n v : Nat) : Nat :=
  let l := rep 36 n
  let h := l <<< 35
  h &&& (v ||| ((v ||| h) - l))

theorem marks_digit (y : Nat) (hy : y < 2^36) (hp : 0 < y) :
    ((2^35) &&& (y ||| ((y ||| (2^35))-1))).testBit 35 = true := by
  rw [Nat.testBit_and,Nat.testBit_two_pow_self,Nat.testBit_or,Bool.true_and]
  by_cases h : y < 2^35
  · rw [Nat.or_two_pow_eq_add_of_lt h,
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 35) (n := y+2^35-1)
        (by omega) (by omega),Bool.or_true]
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 35) (n := y)
        (by omega) hy,Bool.true_or]

theorem marks_succ (n a y : Nat) (hy : y < 2^36) :
    marks (n+1) (2^36*a+y) =
      2^36 * marks n a + (2^35 &&& (y ||| ((y ||| (2^35))-1))) := by
  let l := rep 36 n
  let h := l <<< 35
  have hh : (2^36 * l + 1) <<< 35 = 2^36 * h + 2^35 := by
    unfold h
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  have h1 : (2:Nat)^35 < 2^36 := by decide
  have hp : 1 ≤ y ||| 2^35 := Nat.le_trans (by decide : 1 ≤ 2^35) Nat.right_le_or
  have hv : l ≤ a ||| h := Nat.le_trans Nat.le_shiftLeft Nat.right_le_or
  have hs : (2^36*(a ||| h) + (y ||| 2^35)) - (2^36*l+1) =
      2^36*((a ||| h)-l) + ((y ||| 2^35)-1) := by
    rw [Nat.mul_sub]
    have hi := Nat.mul_le_mul_left (2^36) hv
    omega
  have ht : ((y ||| 2^35)-1) < 2^36 := Nat.lt_of_le_of_lt
    (Nat.sub_le _ _) (Nat.or_lt_two_pow hy h1)
  unfold marks
  dsimp only
  rw [rep_succ _ _ (by decide),hh,split_or _ _ _ _ _ hy h1,hs,
    split_or _ _ _ _ _ hy ht,split_and _ _ _ _ _ h1 (Nat.or_lt_two_pow hy ht)]

theorem marks_bit (n v p s : Nat) (hp : p < n) (hs : s < 36)
    (hv : v.testBit (p*36+s) = true) :
    (marks n v).testBit (p*36+35) = true := by
  induction n generalizing v p with
  | zero => omega
  | succ n ih =>
    let a := v / 2^36
    let y := Nat.mod v (2^36)
    have he : v = 2^36*a+y := (Nat.div_add_mod _ _).symm
    have hy : y < 2^36 := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : (2^35 &&& (y ||| ((y ||| (2^35))-1))) < 2^36 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
    rw [he,marks_succ _ _ _ hy, Nat.testBit_two_pow_mul_add _ hm]
    rw [he,Nat.testBit_two_pow_mul_add _ hy] at hv
    cases p with
    | zero =>
      simp [hs] at hv
      have hz : 0 < y := by
        apply Nat.pos_of_ne_zero
        intro h
        simp [h] at hv
      simpa only [Nat.zero_mul,Nat.zero_add,show (35:Nat) < 36 by decide,ite_true] using marks_digit y hy hz
    | succ p =>
      rw [Nat.succ_mul,ite_eq_right (by omega),show p*36+36+s-36=p*36+s by omega] at hv
      rw [Nat.succ_mul,ite_eq_right (by omega),show p*36+36+35-36=p*36+35 by omega]
      exact ih a p (by omega) hv

theorem swar_bit (n v q : Nat) (hq : q < n)
    (hv : ∀ r : Nat, r < 4 → ∃ s : Nat, s < 36 ∧ v.testBit ((q*4+r)*36+s) = true) :
    (swar (rep 36 (4*n)) v).testBit (q*144 + 35) = true := by
  let u := marks (4*n) v
  have h : ∀ r : Nat, r < 4 → u.testBit (r*36+(q*144+35)) = true := by
    intro r hr
    obtain ⟨s,hs,hv'⟩ := hv r hr
    rw [show r*36+(q*144+35) = (q*4+r)*36+35 by omega]
    exact marks_bit _ _ _ _ (by omega) hs hv'
  change ((u &&& (u >>> 36)) &&& ((u &&& (u >>> 36)) >>> 72)).testBit _ = true
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true_iff]
  exact ⟨⟨by simpa only [Nat.zero_mul,Nat.zero_add] using h 0 (by decide),h 1 (by decide)⟩,
    h 2 (by decide),by rw [← Nat.add_assoc]; exact h 3 (by decide)⟩

def pick : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | gas+1, n, b, v =>
    if v == 0 then [] else
    if n == 1 then [b] else
    let m := n/2
    let s := 144*m
    pick gas m b (Nat.mod v (Nat.shiftLeft 1 s)) ++
      pick gas (n-m) (b+m) (Nat.shiftRight v s)

theorem pick_mem (gas n b v q : Nat) (hn : n ≤ gas) (hq : q < n)
    (hv : v.testBit (q*144+35) = true) : b+q ∈ pick gas n b v := by
  induction gas generalizing n b v q with
  | zero => omega
  | succ g ih =>
    have hne : v ≠ 0 := by intro z; simp [z] at hv
    rw [pick,ite_eq_right (by simpa using hne)]
    by_cases h : n = 1
    · have hz : q = 0 := by omega
      simp [h,hz]
    · rw [ite_eq_right (by simpa using h)]
      dsimp only
      rw [List.mem_append]
      by_cases t : q < n/2
      · left
        apply ih _ _ _ _ (by omega) t
        change (v % (1 <<< (144*(n/2)))).testBit _ = true
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow]
        simp [hv,show q*144+35 < 144*(n/2) by omega]
      · right
        rw [show b+q = b+n/2+(q-n/2) by omega]
        apply ih _ _ _ _ (by omega) (by omega)
        rw [Nat.shiftRight_eq',Nat.testBit_shiftRight,
          show 144*(n/2)+((q-n/2)*144+35) = q*144+35 by omega]
        exact hv

def survivors (n xy z : Nat) : List Nat :=
  let w := rep 144 n
  let u := rep 36 (4*n)
  let hit := swar u (Nat.land xy (Nat.mul z w))
  pick n n 0 (Nat.land hit (Nat.shiftLeft w 35))

theorem keep (n xy z q : Nat) (hq : q < n) (hz : z < 2^144)
    (h : ∀ r : Nat, r < 4 → ∃ s : Nat, s < 36 ∧
      xy.testBit ((q*4+r)*36+s) = true ∧ z.testBit (36*r+s) = true) :
    q ∈ survivors n xy z := by
  have hm : ((rep 144 n) <<< 35).testBit (q*144+35) = true := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm]
    exact (bit_mulrep 144 n (2^35) (by decide) q 35 hq (by decide)).trans Nat.testBit_two_pow_self
  unfold survivors
  dsimp only
  have hp : (swar (rep 36 (4*n)) (xy &&& (z * rep 144 n))).testBit (q*144+35) = true := by
    apply swar_bit n _ q hq
    intro r hr
    obtain ⟨s,hs,ha,hb⟩ := h r hr
    refine ⟨s,hs,?_⟩
    rw [Nat.testBit_and,ha,Bool.true_and,show (q*4+r)*36+s=q*144+(36*r+s) by omega,
      bit_mulrep 144 _ _ hz _ _ hq (by omega)]
    exact hb
  have ht := pick_mem n n 0 (swar (rep 36 (4*n)) (xy &&& (z * rep 144 n)) &&&
    (rep 144 n <<< 35)) q (Nat.le_refl n) hq (by rw [Nat.testBit_and,hp,hm];rfl)
  rw [Nat.zero_add] at ht
  exact ht

theorem keep_xyz (xs ys : List Nat) (i j x y z : Nat)
    (hx : ∀ t ∈ xs, t < 2^144) (hy : ∀ t ∈ ys, t < 2^144) (hz : z < 2^144)
    (hxi : xs[i]? = some x) (hyj : ys[j]? = some y)
    (h : ∀ r : Nat, r<4 → ∃ a b c : Nat, a<6 ∧ b<6 ∧ c<6 ∧
      x.testBit (36*r+6*a+b) = true ∧ y.testBit (36*r+6*b+c) = true ∧
      z.testBit (36*r+6*a+c) = true) :
    j*xs.length+i ∈ survivors (xs.length*ys.length) (prepare xs ys) z := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hxi
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hyj
  have hu := Nat.mul_le_mul_right xs.length hj
  rw [Nat.succ_mul,Nat.mul_comm ys.length] at hu
  have hq : j*xs.length+i < xs.length*ys.length := by omega
  apply keep _ _ _ _ hq hz
  intro r hr
  obtain ⟨a,b,c,ha,hb,hc,hx',hy',hz'⟩ := h r hr
  refine ⟨a*6+c,by omega,?_,by rw [show 36*r+(a*6+c)=36*r+6*a+c by omega];exact hz'⟩
  let p := (j*xs.length+i)*4+r
  have hp : p < 4*xs.length*ys.length := by unfold p; rw [Nat.mul_assoc]; omega
  apply times_mem _ _ p _ _ a b c hp ha hb hc
  · have hl := left_bits hx hxi hj (36*r+6*a+b) (by omega)
    rw [show (j*xs.length+i)*144+(36*r+6*a+b)=p*36+(a*6+b) by unfold p;omega] at hl
    exact hl.trans hx'
  · have ht := right_bits hy hyj hi (36*r+6*b+c) (by omega)
    rw [show (j*xs.length+i)*144+(36*r+6*b+c)=p*36+(b*6+c) by unfold p;omega] at ht
    exact ht.trans hy'

end Gate

def screen (xs ys zs : List Nat) : List (Nat × Nat × Nat) :=
  let nx := xs.length
  let n := nx*ys.length
  let xy := Gate.prepare xs ys
  zs.zipIdx.flatMap fun zk =>
    (Gate.survivors n xy zk.1).map fun t => (Nat.mod t nx, t / nx, zk.2)

theorem screen_mem (xs ys zs : List Nat) (i j k x y z : Nat)
    (hx : ∀ t ∈ xs, t < 2^144) (hy : ∀ t ∈ ys, t < 2^144) (hz : ∀ t ∈ zs, t < 2^144)
    (hxi : xs[i]? = some x) (hyj : ys[j]? = some y) (hzk : zs[k]? = some z)
    (h : ∀ r : Nat, r<4 → ∃ a b c : Nat, a<6 ∧ b<6 ∧ c<6 ∧
      x.testBit (36*r+6*a+b) = true ∧ y.testBit (36*r+6*b+c) = true ∧
      z.testBit (36*r+6*a+c) = true) :
    (i,j,k) ∈ screen xs ys zs := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hxi
  have hm := Gate.keep_xyz xs ys i j x y z hx hy (hz _ (List.mem_of_getElem? hzk)) hxi hyj h
  apply List.mem_flatMap.mpr
  refine ⟨(z,k), List.mk_mem_zipIdx_iff_getElem?.mpr hzk, List.mem_map.mpr ⟨_,hm,?_⟩⟩
  change ((j*xs.length+i) % xs.length,(j*xs.length+i)/xs.length,k) = (i,j,k)
  rw [Nat.mul_comm j xs.length,Nat.mul_add_div (by omega : 0 < xs.length),Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

end KTen


