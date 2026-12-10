import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Tree
namespace O08DProduct
open Finset O08DWords

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (sumN f k) (f k)

theorem sumN_eq (f : ℕ → ℕ) (k : ℕ) : sumN f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, sum_range_succ]

def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => f i + ((pack w f k (i+1)) <<< w)

theorem pack_eq (w : ℕ) (f : ℕ → ℕ) (n o : ℕ) :
    pack w f n o = word (2^w) n (fun i => f (o+i)) := by
  induction n generalizing o with
  | zero => simp [pack, word]
  | succ n ih =>
    rw [show n+1 = 1+n by omega, O08DWords.split]
    simp only [word, range_one, sum_singleton, pow_zero, mul_one, Nat.add_zero, pow_one]
    rw [show 1+n=n+1 by omega, pack, ih, Nat.shiftLeft_eq, Nat.mul_comm _ (2^w)]
    simp only [word, Nat.add_assoc]

def width (N : ℕ) := 2*N+20
def cut (N x : ℕ) := Nat.land x ((1 <<< N)-1)
theorem cut_eq (N x : ℕ) : cut N x = x % (2^N) := by
  simp [cut, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]

def wordProduct (N n m : ℕ) (a b : ℕ → ℕ) (j : ℕ) :=
  sumN (fun u =>
    (pack (width N) (fun i => cut N (a (n*u+i))) n 0) *
    (pack (width N) (fun i => cut N (b (n*((j+m-u) % m)+i))) n 0)) m

def outDigit (N n i z : ℕ) := cut N (Nat.add
  (cut N (z >>> (width N*i)))
  (cut N (z >>> (width N*(i+n)))))

def digit (N n m : ℕ) (a b : ℕ → ℕ) (j k : ℕ) :=
  ∑ u ∈ range m, ∑ i ∈ range n, ∑ h ∈ range n,
    if i+h=k then cut N (a (n*u+i)) * cut N (b (n*((j+m-u) % m)+h)) else 0

theorem wordProduct_eq (N n m : ℕ) (a b : ℕ → ℕ) (j : ℕ) :
    wordProduct N n m a b j = word (2^width N) (2*n) (digit N n m a b j) := by
  unfold wordProduct
  rw [sumN_eq]
  simp only [pack_eq, Nat.zero_add, word, digit, sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  have hin : i+h ∈ range (2*n) := mem_range.mpr (by have := mem_range.mp hi; have := mem_range.mp hh; omega)
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hin, pow_add]
  ring

theorem digit_bound {N n m : ℕ} (a b : ℕ → ℕ) (j k : ℕ) (hsize : m*n*n < 2^20) :
    digit N n m a b j k < 2^width N := by
  have hb (x : ℕ) : cut N x ≤ 2^N := by rw [cut_eq]; exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  have each (u i h : ℕ) : (if i+h=k then cut N (a (n*u+i)) * cut N (b (n*((j+m-u) % m)+h)) else 0) ≤ 2^N*2^N := by
    split <;> first | exact Nat.mul_le_mul (hb _) (hb _) | omega
  have h := sum_le_sum (s := range m) (fun u _ => sum_le_sum (s := range n) (fun i _ =>
    sum_le_sum (s := range n) (fun h _ => each u i h)))
  change digit N n m a b j k ≤ _ at h
  simp only [sum_const, card_range, Nat.nsmul_eq_mul] at h
  calc
    _ ≤ m*(n*(n*(2^N*2^N))) := h
    _ = (m*n*n)*(2^N*2^N) := by ring
    _ < 2^20*(2^N*2^N) := Nat.mul_lt_mul_of_pos_right hsize (by positivity)
    _ = 2^width N := by rw [width, pow_add, two_mul, pow_add]; ring

theorem cut_lane (N w i z : ℕ) (hle : N ≤ w) :
    cut N (z >>> (w*i)) = (lane w i z) % 2^N := by
  unfold lane
  rw [cut_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hle)]

theorem outDigit_eq {N n m : ℕ} (a b : ℕ → ℕ) (j i : ℕ) (hi : i<n) (hs : m*n*n < 2^20) :
    outDigit N n i (wordProduct N n m a b j) =
      (digit N n m a b j i + digit N n m a b j (i+n)) % 2^N := by
  rw [wordProduct_eq]
  unfold outDigit
  have hw : N ≤ width N := by unfold width; omega
  rw [cut_eq, cut_lane _ _ _ _ hw, cut_lane _ _ _ _ hw,
    lane_word _ _ _ (fun k _ => digit_bound a b j k hs) (by omega),
    lane_word _ _ _ (fun k _ => digit_bound a b j k hs) (by omega)]
  exact (Nat.add_mod _ _ _).symm



theorem foldIndex {n v i h : ℕ} (hv : v<n) (hi : i<n) (hh : h<n) :
    i+h=v ∨ i+h=v+n ↔ h=(v+n-i) % n := by
  by_cases hle : i ≤ v
  · have he : v+n-i = (v-i)+n := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : v+n-i<n)]
    omega

theorem digit_fold {N n m : ℕ} (a b : ℕ → ℕ) (j v : ℕ) (hv : v<n) :
    digit N n m a b j v + digit N n m a b j (v+n) =
    ∑ u ∈ range m, ∑ i ∈ range n,
      cut N (a (n*u+i)) * cut N (b (n*((j+m-u) % m) + (v+n-i) % n)) := by
  unfold digit
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  have hr : (v+n-i) % n ∈ range n := mem_range.mpr (Nat.mod_lt _ (by omega))
  rw [sum_eq_single_of_mem _ hr]
  · have h := (foldIndex hv (mem_range.mp hi) (mem_range.mp hr)).mpr rfl
    rcases h with h|h <;> simp [h, show n ≠ 0 by omega]
  · intro h hh hn
    have hh' := mt (foldIndex hv (mem_range.mp hi) (mem_range.mp hh)).mp hn
    simp [not_or.mp hh' |>.1, not_or.mp hh' |>.2]

def strictN {α : Type} (z : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn z (k 0) (fun t => k (Nat.succ t))

theorem strictN_eq {α : Type} (z : ℕ) (k : ℕ → α) : strictN z k = k z := by cases z <;> rfl

def row (N n m : ℕ) (a b : ℕ → ℕ) (j : ℕ) : List ℕ :=
  strictN (wordProduct N n m a b j) fun z => (List.range n).map (fun i => outDigit N n i z)

theorem row_get {N n m : ℕ} (a b : ℕ → ℕ) (j v : ℕ) (hv : v<n) (hs : m*n*n < 2^20) :
    (row N n m a b j).getD v 0 ≡
    ∑ u ∈ range m, ∑ i ∈ range n, a (n*u+i) * b (n*((j+m-u) % m) + (v+n-i) % n) [MOD 2^N] := by
  have hget : (row N n m a b j).getD v 0 = outDigit N n v (wordProduct N n m a b j) := by
    simp [row, strictN_eq, List.getD_eq_getElem?_getD, hv]
  rw [hget, outDigit_eq a b j v hv hs, digit_fold a b j v hv]
  apply Nat.ModEq.trans (Nat.mod_modEq _ _)
  apply Nat.ModEq.sum
  intro u _
  apply Nat.ModEq.sum
  intro i _
  simp only [cut_eq]
  exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)

end O08DProduct

namespace O08DProduct
open Finset O08DWords O08DCountPoly O08DHist16 O08DCenter O08DScale16Edges

def cdivRect (n m c d : ℕ) : ℕ :=
  n * ((c / n + m - d / n) % m) + (c % n + n - d % n) % n

def gopRect (n m c d : ℕ) : ℕ :=
  n * ((c / n + d / n) % m) + (c % n + d % n) % n

structure Layout {q : ℕ} (G : GroupSpec q) where
  n : ℕ
  m : ℕ
  hn : 0 < n
  size_eq : G.size = n*m
  small : m*n*n < 2^20
  div_eq : G.cdiv = cdivRect n m

noncomputable abbrev term {q : ℕ} (G : GroupSpec q) (k c : ℕ) :=
  (tp G B0 (fun t => logBin t - origin) k c).eval (2^24)

def Valid {q : ℕ} (G : GroupSpec q) (k N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ c < G.size, a c ≡ term G k c [MOD 2^N]

theorem valid_le {q k l h : ℕ} {G : GroupSpec q} {a : ℕ → ℕ}
    (ha : Valid G k h a) (hl : l ≤ h) : Valid G k l a :=
  fun c hc => (ha c hc).of_dvd (pow_dvd_pow 2 hl)

theorem term_add {q : ℕ} (G : GroupSpec q) (k l c : ℕ) (hc : c<G.size) :
    term G (k+l) c = ∑ d ∈ range G.size, term G k d * term G l (G.cdiv c d) := by
  rw [term, tp_add G _ _ k l c hc, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul]

def atRows (n : ℕ) (rows : ℕ → List ℕ) (c : ℕ) : ℕ :=
  (rows (c/n)).getD (c % n) 0

theorem next {q k l N : ℕ} {G : GroupSpec q} (L : Layout G)
    (a b : ℕ → ℕ) (rows : ℕ → List ℕ)
    (ha : Valid G k N a) (hb : Valid G l N b)
    (hr : ∀ j < L.m, rows j = row N L.n L.m a b j) :
    Valid G (k+l) N (atRows L.n rows) := by
  intro c hc
  have hn := L.hn
  have hc' : c < L.n * L.m := L.size_eq ▸ hc
  have hj : c/L.n < L.m := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using hc')
  rw [atRows, hr _ hj, term_add G k l c hc]
  apply (row_get a b (c/L.n) (c % L.n) (Nat.mod_lt _ hn) L.small).trans
  rw [L.size_eq, O08DFourier.sum_range_mul]
  apply Nat.ModEq.sum
  intro u hu
  apply Nat.ModEq.sum
  intro i hi
  have hi' := mem_range.mp hi
  have hu' := mem_range.mp hu
  have hd : i+L.n*u < G.size := by rw [L.size_eq]; calc
    _ < L.n*(u+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hu'
  have hdiv : G.cdiv c (i+L.n*u) = L.n*((c/L.n+L.m-u) % L.m) + (c % L.n+L.n-i) % L.n := by
    rw [L.div_eq, cdivRect, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hi', Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  rw [← hdiv, Nat.add_comm (L.n*u) i]
  exact (ha _ hd).mul (hb _ (G.cdiv_lt c hc _ hd))

end O08DProduct

namespace O08DProduct
open Finset O08DCountPoly O08DHist16 O08DModCommon O08DStride4 O08DCenter O08DScale16Edges

def window (z1 z2 z3 z4 z5 z6 z7 : ℕ) : LeafWin :=
  extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7)
    z1 z2 z3 z4 z5 z6 z7

noncomputable def outputs (z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  bindLW (window z1 z2 z3 z4 z5 z6 z7) fun w => (finLo w, finHi w)

def pick (c d : ℕ) : ℤ := if d=c then 1 else 0

theorem pick_sum {R : Type} [CommRing R] (f : ℕ → R) {n c : ℕ} (hc : c<n) :
    (∑ d ∈ range n, ((pick c d : ℤ) : R) * f d) = f c := by
  simp [pick, ite_mul, mem_range.mpr hc]

theorem coord {q k : ℕ} {G : GroupSpec q} {z : ℕ → ℕ} (h : Valid G k (lenBits k) z)
    {c : ℕ} (hc : c<G.size) :
    ((z c : ℕ) : ZMod (2^lenBits k)) = sumK G k (2^lenBits k) (pick c) := by
  unfold sumK
  rw [pick_sum _ hc]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h c hc)

noncomputable abbrev shortSum (q a M : ℕ) (f : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ → ℤ) : ZMod M :=
  ∑ i ∈ range nodes, (f q B0 logBin a (4*(start+i)) : ZMod M) * ((2^96 : ℕ) : ZMod M)^i

theorem outputs_sound {q M : ℕ} (G : GroupSpec q) (hM : M=2^(96*nodes))
    (z1 z2 z3 z4 z5 z6 z7 : ℕ → ℕ)
    (h1 : Valid G 1 (lenBits 1) z1) (h2 : Valid G 2 (lenBits 2) z2)
    (h3 : Valid G 3 (lenBits 3) z3) (h4 : Valid G 4 (lenBits 4) z4)
    (h5 : Valid G 5 (lenBits 5) z5) (h6 : Valid G 6 (lenBits 6) z6)
    (h7 : Valid G 7 (lenBits 7) z7) {c : ℕ} (hc : c<G.size)
    {p : ℕ × ℕ} (hp : p=outputs (z1 c) (z2 c) (z3 c) (z4 c) (z5 c) (z6 c) (z7 c)) :
    ((p.1 : ℕ) : ZMod M) = shortSum q (G.res c) M O08DShortBridge.shortLoGen ∧
    ((p.2 : ℕ) : ZMod M) = shortSum q (G.res c) M O08DShortBridge.shortHiGen := by
  have hs : ∀ d<G.size, |pick c d| ≤ 1 := by intro d _; unfold pick; split <;> decide
  unfold outputs at hp
  rw [bindLW_eq] at hp
  have h := mkTPair G hM rfl rfl rfl rfl rfl rfl rfl (pick c) hs
    (window (z1 c) (z2 c) (z3 c) (z4 c) (z5 c) (z6 c) (z7 c))
    (coord h1 hc) (coord h2 hc) (coord h3 hc) (coord h4 hc)
    (coord h5 hc) (coord h6 hc) (coord h7 hc) rfl (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  exact ⟨h.1.trans (pick_sum _ hc),h.2.trans (pick_sum _ hc)⟩

end O08DProduct

namespace O08DHalf
open Finset O08DProduct O08DCountPoly

def sumI (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => sumI f k + f k
theorem sumI_eq (f : ℕ → ℤ) (k : ℕ) : sumI f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [sumI]
  | succ k ih => simp [sumI,ih,sum_range_succ]

structure Plan where
  r : ℕ
  d : ℕ
  base : ℕ → ℕ
  ext : ℕ → ℕ
  div : ℕ → ℕ → ℕ
  carry : ℕ → ℕ → ℕ
  rp : 0 < r
  dp : 0 < d

def size (P : Plan) := P.r * P.d
def chi (a b : ℕ) : ℤ := (-1)^((a % 2)*(b % 2)+(a/2)*(b/2))
def w (P : Plan) (t x : ℕ) : ℤ := if t % P.r=P.base x then chi (t/P.r) (P.ext x) else 0
def left (P : Plan) (t p : ℕ) := P.r*(t/P.r)+p
def right (P : Plan) (t p : ℕ) := left P t (P.div (t % P.r) p)
def sig (P : Plan) (t p : ℕ) := chi (t/P.r) (P.carry (t % P.r) p)

structure Spec {q : ℕ} (G : GroupSpec q) (P : Plan) where
  sz : G.size = size P
  bl : ∀ x < size P, P.base x < P.r
  dl : ∀ x < P.r, ∀ y < P.r, P.div x y < P.r
  mult : ∀ t < size P, ∀ x < size P, ∀ y < size P,
    sig P t (P.base x) * chi (t/P.r) (P.ext x) * w P (right P t (P.base x)) y = w P t (G.gop x y)
  inv : ∀ c < size P, ∀ x < size P, sumI (fun t => w P t c*w P t x) (size P) = if c=x then (P.d:ℤ) else 0

theorem left_lt (P : Plan) {t p : ℕ} (ht : t<size P) (hp : p<P.r) : left P t p < size P := by
  have h : t/P.r<P.d := (Nat.div_lt_iff_lt_mul P.rp).mpr (by simpa [size,Nat.mul_comm] using ht)
  calc left P t p < P.r*(t/P.r+1) := by simp only [left,Nat.mul_succ]; omega
       _ ≤ size P := Nat.mul_le_mul_left _ h

theorem w_left (P : Plan) (t p x : ℕ) (hp : p<P.r) :
    w P (left P t p) x = if p=P.base x then chi (t/P.r) (P.ext x) else 0 := by
  simp only [w,left,Nat.add_comm (P.r*(t/P.r)) p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,
    Nat.add_mul_div_left _ _ P.rp,Nat.div_eq_of_lt hp,Nat.zero_add]

theorem coeff {q : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P) {t x y : ℕ}
    (ht : t<size P) (hx : x<size P) (hy : y<size P) :
    (∑ p ∈ range P.r, sig P t p * w P (left P t p) x * w P (right P t p) y) = w P t (G.gop x y) := by
  rw [sum_eq_single (P.base x)]
  · rw [w_left P _ _ _ (S.bl x hx),ite_eq_left rfl,S.mult t ht x hx y hy]
  · intro b hb hne; rw [w_left P _ _ _ (mem_range.mp hb),ite_eq_right hne];ring
  · intro h; exact (h (mem_range.mpr (S.bl x hx))).elim

def forward (P : Plan) (a : ℕ → ℤ) (t : ℕ) := sumI (fun x =>
  if w P t x = 0 then 0 else w P t x * a x) (size P)

theorem forward_eq (P : Plan) (a : ℕ → ℤ) (t : ℕ) :
    forward P a t = ∑ x ∈ range (size P), w P t x * a x := by
  rw [forward,sumI_eq];apply sum_congr rfl;intro x _
  by_cases h : w P t x=0 <;> simp [h]

theorem switch {q : ℕ} (G : GroupSpec q) {x : ℕ} (hx : x<G.size) (f : ℕ → ℕ → ℤ) :
    (∑ c ∈ range G.size, f c (G.cdiv c x)) = ∑ y ∈ range G.size, f (G.gop x y) y := by
  apply sum_bij' (fun c _ => G.cdiv c x) (fun y _ => G.gop x y)
  · intro c hc;exact mem_range.mpr (G.cdiv_lt c (mem_range.mp hc) x hx)
  · intro y hy;exact mem_range.mpr (G.gop_lt x hx y (mem_range.mp hy))
  · intro c hc;exact (G.gop_eq_iff x hx _ (G.cdiv_lt _ (mem_range.mp hc) _ hx) _ (mem_range.mp hc)).mpr rfl
  · intro y hy;exact ((G.gop_eq_iff x hx _ (mem_range.mp hy) _ (G.gop_lt x hx _ (mem_range.mp hy))).mp rfl).symm
  · intro c hc;rw [(G.gop_eq_iff x hx _ (G.cdiv_lt _ (mem_range.mp hc) _ hx) _ (mem_range.mp hc)).mpr rfl]

theorem mul_law {q : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P) (a b : ℕ → ℤ)
    {t : ℕ} (ht : t<size P) :
    (∑ p ∈ range P.r, sig P t p * forward P a (left P t p) * forward P b (right P t p)) =
    forward P (fun c => ∑ x ∈ range G.size, a x * b (G.cdiv c x)) t := by
  simp only [forward_eq,mul_sum,sum_mul]
  conv_lhs => rw [sum_comm];arg 2;ext x;rw [sum_comm]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [← S.sz,sum_comm]
  rw [← S.sz]
  apply sum_congr rfl
  intro x hx
  rw [switch G (mem_range.mp hx) (fun c y => w P t c * (a x * b y)),S.sz]
  apply sum_congr rfl
  intro y hy
  calc
    _ = (∑ p ∈ range P.r, sig P t p * w P (left P t p) x * w P (right P t p) y) * (a x * b y) := by
      rw [sum_mul];apply sum_congr rfl;intro p _;ring
    _ = _ := by rw [coeff S ht (S.sz ▸ mem_range.mp hx) (mem_range.mp hy)]

theorem inv_law {q : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P) (a : ℕ → ℤ) (c : ℕ) (hc : c<size P) :
    (∑ t ∈ range (size P), w P t c * forward P a t) = P.d*a c := by
  simp only [forward_eq,mul_sum];rw [sum_comm]
  calc
    _ = ∑ x ∈ range (size P), (sumI (fun t => w P t c*w P t x) (size P))*a x := by
      apply sum_congr rfl;intro x _;rw [sumI_eq,sum_mul];apply sum_congr rfl;intro t _;ring
    _ = _ := by
      apply Eq.trans (sum_congr rfl (fun x hx => congrArg (fun n : ℤ => n*a x) (S.inv c hc x (mem_range.mp hx))))
      simp [hc,Finset.sum_ite_eq,ite_mul]

end O08DHalf
namespace O08DHalf
open Finset O08DProduct O08DCountPoly

def modn (P : Plan) (N : ℕ) := P.d <<< N
theorem modn_eq (P : Plan) (N : ℕ) : modn P N = P.d*2^N := Nat.shiftLeft_eq _ _
theorem modn_pos (P : Plan) (N : ℕ) : 0 < modn P N := by rw [modn_eq];exact Nat.mul_pos P.dp (Nat.two_pow_pos _)

def remN (P : Plan) (N : ℕ) (a : ℤ) := (a % (modn P N : ℤ)).toNat
theorem rem_cast (P : Plan) (N : ℕ) (a : ℤ) : (remN P N a : ℤ) = a % (modn P N : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (modn_pos P N).ne'))

def Good {q : ℕ} (G : GroupSpec q) (P : Plan) (k N : ℕ) (a : ℕ → ℕ) :=
  ∀ t<size P, (a t : ℤ) ≡ forward P (fun x => (term G k x : ℤ)) t [ZMOD (modn P N:ℤ)]

theorem good_le {q k N M : ℕ} {G : GroupSpec q} {P : Plan} {a : ℕ → ℕ}
    (h : Good G P k M a) (hle : N≤M) : Good G P k N a := by
  intro t ht
  apply (h t ht).of_dvd
  exact_mod_cast (show modn P N ∣ modn P M by rw [modn_eq,modn_eq];exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 hle))

def start (P : Plan) (N : ℕ) (a : ℕ → ℕ) (t : ℕ) := remN P N (forward P (fun i => (a i : ℤ)) t)

theorem initial {q N : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P) (a z : ℕ → ℕ)
    (ha : ∀ c<G.size, a c=term G 1 c) (hz : ∀ t<size P, z t=start P N a t) : Good G P 1 N z := by
  intro t ht
  rw [hz _ ht,start,rem_cast]
  apply (Int.mod_modEq _ _).trans
  apply congrArg (fun x : ℤ => x % (modn P N : ℤ))
  rw [forward_eq,forward_eq]
  apply sum_congr rfl;intro x hx;rw [ha x (S.sz ▸ mem_range.mp hx)]

def mulAt (P : Plan) (N : ℕ) (a b : ℕ → ℕ) (t : ℕ) :=
  remN P N (sumI (fun p => sig P t p * ((a (left P t p) % modn P N : ℕ):ℤ) *
    ((b (right P t p) % modn P N : ℕ):ℤ)) P.r)

theorem next {q k l N : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P) (a b z : ℕ → ℕ)
    (ha : Good G P k N a) (hb : Good G P l N b) (hz : ∀ t<size P, z t=mulAt P N a b t) :
    Good G P (k+l) N z := by
  intro t ht
  rw [hz _ ht,mulAt,rem_cast]
  apply (Int.mod_modEq _ _).trans
  rw [sumI_eq]
  have convert (v : ℕ) : ((v % modn P N : ℕ):ℤ) ≡ (v:ℤ) [ZMOD (modn P N:ℤ)] := by exact_mod_cast Nat.mod_modEq v (modn P N)
  refine (Int.ModEq.sum (s:=range P.r) (fun p hp => ((Int.ModEq.refl (sig P t p)).mul
    ((convert _).trans (ha _ (left_lt P ht (mem_range.mp hp))))).mul ((convert _).trans (hb _
      (left_lt P ht (S.dl _ (Nat.mod_lt _ P.rp) p (mem_range.mp hp))))))).trans ?_
  change (∑ p ∈ range P.r, sig P t p * forward P (fun x => (term G k x : ℤ)) (left P t p) * forward P (fun x => (term G l x : ℤ)) (right P t p)) ≡ _ [ZMOD (modn P N:ℤ)]
  rw [mul_law S (fun x => (term G k x : ℤ)) (fun x => (term G l x : ℤ)) ht]
  apply congrArg (fun x : ℤ => x % (modn P N : ℤ))
  rw [forward_eq,forward_eq]
  apply sum_congr rfl;intro c hc
  rw [term_add G k l c (S.sz ▸ mem_range.mp hc)]
  simp only [Nat.cast_sum,Nat.cast_mul]

def invValue (P : Plan) (a : ℕ → ℕ) (c : ℕ) := sumI (fun t =>
  if w P t c=0 then 0 else w P t c*(a t:ℤ)) (size P)

theorem invValue_eq (P : Plan) (a : ℕ → ℕ) (c : ℕ) :
    invValue P a c = ∑ t ∈ range (size P), w P t c*(a t:ℤ) := by
  rw [invValue,sumI_eq];apply sum_congr rfl;intro t _
  by_cases h : w P t c=0 <;> simp [h]

def recover (P : Plan) (N : ℕ) (a : ℕ → ℕ) (c : ℕ) := remN P N (invValue P a c) / P.d

theorem recover_valid {q k N : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P)
    {a : ℕ → ℕ} (ha : Good G P k N a) : Valid G k N (recover P N a) := by
  intro c hc
  have h : invValue P a c ≡ (P.d * term G k c : ℕ) [ZMOD (modn P N:ℤ)] := by
    rw [invValue_eq,Nat.cast_mul,← inv_law S (fun x => (term G k x:ℤ)) c (S.sz ▸ hc)]
    exact Int.ModEq.sum (fun t ht => (Int.ModEq.refl _).mul (ha t (mem_range.mp ht)))
  rw [recover,remN,show invValue P a c % (modn P N:ℤ) = ((P.d * term G k c:ℕ):ℤ) % (modn P N:ℤ) from h,
    ← Int.natCast_mod,Int.toNat_natCast,modn_eq,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ P.dp]
  exact Nat.mod_modEq _ _

end O08DHalf
namespace O08DHalf
open Finset O08DCountPoly

def paired (d : ℕ → ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  if i<d i then 2*f i else if i=d i then f i else 0

theorem sum_paired (n : ℕ) (d : ℕ → ℕ) (f : ℕ → ℤ)
    (hd : ∀ i<n, d i<n) (hi : ∀ i<n, d (d i)=i) (hs : ∀ i<n, f (d i)=f i) :
    (∑ i ∈ range n, paired d f i) = ∑ i ∈ range n, f i := by
  have e : (∑ i ∈ range n, paired d f (d i)) = ∑ i ∈ range n, paired d f i := by
    apply sum_bij' (fun i _ => d i) (fun i _ => d i)
    · intro i h;exact mem_range.mpr (hd i (mem_range.mp h))
    · intro i h;exact mem_range.mpr (hd i (mem_range.mp h))
    · intro i h;exact hi i (mem_range.mp h)
    · intro i h;exact hi i (mem_range.mp h)
    · intro i _;rfl
  have h : (∑ i ∈ range n, paired d f i) + (∑ i ∈ range n, paired d f (d i)) =
      (∑ i ∈ range n, f i) + ∑ i ∈ range n, f i := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hh
    unfold paired
    rw [hi i (mem_range.mp hh),hs i (mem_range.mp hh)]
    rcases lt_trichotomy i (d i) with h|h|h
    · simp [h,Nat.not_lt.mpr h.le,Ne.symm h.ne,two_mul]
    · rw [← h];simp
    · simp [h,Nat.not_lt.mpr h.le,Ne.symm h.ne,two_mul]
  rw [e] at h
  omega

structure Twist (P : Plan) where
  inv : ∀ i<P.r, ∀ p<P.r, P.div i (P.div i p)=p
  sym : ∀ i<P.r, ∀ p<P.r, P.carry i (P.div i p)=P.carry i p

def sqAt (P : Plan) (N : ℕ) (a : ℕ → ℕ) (t : ℕ) :=
  remN P N (sumI (paired (P.div (t % P.r)) (fun p => sig P t p *
    ((a (left P t p) % modn P N : ℕ):ℤ) * ((a (right P t p) % modn P N : ℕ):ℤ))) P.r)

theorem sqAt_eq {q : ℕ} {G : GroupSpec q} {P : Plan} (S : Spec G P) (T : Twist P)
    (N : ℕ) (a : ℕ → ℕ) (t : ℕ) : sqAt P N a t = mulAt P N a a t := by
  unfold sqAt mulAt
  congr 1
  rw [sumI_eq,sumI_eq]
  apply sum_paired
  · exact S.dl _ (Nat.mod_lt _ P.rp)
  · exact T.inv _ (Nat.mod_lt _ P.rp)
  · intro i hi
    simp only [right,sig,T.sym _ (Nat.mod_lt _ P.rp) _ hi,T.inv _ (Nat.mod_lt _ P.rp) _ hi]
    ring
end O08DHalf
namespace O08DHalf
open Finset O08DCountPoly

structure SmallSpec {q : ℕ} (G : GroupSpec q) (P : Plan) where
  sz : G.size=size P
  bl : ∀ x<size P, P.base x<P.r
  dl : ∀ i<P.r, ∀ p<P.r, P.div i p<P.r
  uniq : ∀ i<P.r, ∀ j<P.r, ∀ p<P.r, P.div i p=P.div j p → i=j
  act : ∀ x<size P, ∀ y<size P, P.div (P.base (G.gop x y)) (P.base x)=P.base y
  phase : ∀ u<P.d, ∀ x<size P, ∀ y<size P,
    chi u (P.carry (P.base (G.gop x y)) (P.base x)) * chi u (P.ext x) * chi u (P.ext y) = chi u (P.ext (G.gop x y))
  ortho : ∀ c<size P, ∀ x<size P,
    sumI (fun u => if P.base c=P.base x then chi u (P.ext c)*chi u (P.ext x) else 0) P.d =
      if c=x then (P.d:ℤ) else 0

theorem expand {q : ℕ} {G : GroupSpec q} {P : Plan} (S : SmallSpec G P) : Spec G P where
  sz := S.sz
  bl := S.bl
  dl := S.dl
  mult := by
    intro t ht x hx y hy
    have hr := Nat.mod_lt t P.rp
    have hd : t/P.r<P.d := (Nat.div_lt_iff_lt_mul P.rp).mpr (by simpa [size,Nat.mul_comm] using ht)
    have hxy := S.bl _ (S.sz ▸ G.gop_lt x (S.sz ▸ hx) y (S.sz ▸ hy))
    have ha := S.act x hx y hy
    rw [right,w_left _ _ _ _ (S.dl _ hr _ (S.bl _ hx)),w,sig]
    by_cases h : t % P.r=P.base (G.gop x y)
    · rw [h,ha,ite_eq_left rfl,ite_eq_left rfl];exact S.phase _ hd x hx y hy
    · have hn : P.div (t % P.r) (P.base x) ≠ P.base y := fun e => h (S.uniq _ hr _ hxy _ (S.bl _ hx) (e.trans ha.symm))
      rw [ite_eq_right hn,ite_eq_right h,mul_zero]
  inv := by
    intro c hc x hx
    rw [← S.ortho c hc x hx,sumI_eq,sumI_eq,size,O08DFourier.sum_range_mul]
    apply sum_congr rfl
    intro u _
    have hw (i z : ℕ) (hi : i<P.r) : w P (i+P.r*u) z = if i=P.base z then chi u (P.ext z) else 0 := by
      simp only [w,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ P.rp,Nat.div_eq_of_lt hi,Nat.zero_add]
    rw [sum_eq_single (P.base c)]
    · rw [hw _ _ (S.bl _ hc),hw _ _ (S.bl _ hc),ite_eq_left rfl]
      split_ifs <;> simp_all
    · intro i hi hn;rw [hw _ _ (mem_range.mp hi),ite_eq_right hn,zero_mul]
    · intro h;exact (h (mem_range.mpr (S.bl _ hc))).elim

end O08DHalf
