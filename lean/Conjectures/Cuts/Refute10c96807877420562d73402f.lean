import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.ModEq
namespace Torus
open Finset
def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def row (d : ℕ) :=
  let w := repMask d ((12518 / d).log2 + 1)
  (w <<< (2*d)) ||| (w <<< (4610820 % d))

def tree (a : ℕ) : ℕ → ℕ
  | 0 => if a ≤ 2147 then row a else 0
  | k+1 => tree a k ||| tree (a+2^k) k

def pairs := ((tree 2 12 ||| 3) ^^^ ((1 <<< 12518)-1)) % (1 <<< 12518)
theorem row_spec {d p : ℕ} (hd : 2 ≤ d) (hp : p < 12518) :
    (row d).testBit p = true ↔ (2*d ≤ p ∧ d ∣ p) ∨ d ∣ 4610820-p := by
  have hpow := Nat.lt_pow_succ_log_self (b := 2) (by omega) (12518 / d)
  have hbig : 12518 < d * 2^(Nat.log 2 (12518 / d)+1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (by omega)]
    exact hpow
  simp only [row, Nat.log2_eq_log_two, Nat.testBit_or, Nat.testBit_shiftLeft,
    testBit_repMask d (by omega), Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  apply or_congr
  · by_cases h : 2*d ≤ p
    · have e := Nat.dvd_sub_iff_left h (show d ∣ 2*d from dvd_mul_left _ _)
      simp [h, e, show p-2*d < d*2^(Nat.log 2 (12518/d)+1) by omega]
    · simp [h]
  · rw [← Nat.modEq_iff_dvd' (by omega : p ≤ 4610820)]
    constructor
    · rintro ⟨h,he,_⟩
      have he' := (Nat.modEq_iff_dvd' h).mpr he
      exact he'.symm.trans (by simp [Nat.ModEq])
    · intro h
      have e : 4610820 % d = p % d := h.symm
      have hl : 4610820 % d ≤ p := e ▸ Nat.mod_le _ _
      exact ⟨hl, (Nat.modEq_iff_dvd' hl).mp (by simp [Nat.ModEq,e]), by omega⟩

theorem tree_spec {p : ℕ} (hp : p < 12518) (k a : ℕ) (ha : 2 ≤ a) :
    (tree a k).testBit p = true ↔ ∃ d, a ≤ d ∧ d < a+2^k ∧ d ≤ 2147 ∧
    ((2*d ≤ p ∧ d ∣ p) ∨ d ∣ 4610820-p) := by
  induction k generalizing a with
  | zero =>
    rw [tree, pow_zero]
    by_cases h : a ≤ 2147
    · rw [if_pos h, row_spec ha hp]
      exact ⟨fun he => ⟨a,by omega,by omega,h,he⟩,fun ⟨d,h1,h2,_,he⟩ => by
        rwa [show a = d by omega]⟩
    · simp only [if_neg h, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      rintro ⟨d,h1,h2,h3,_⟩
      omega
  | succ k ih =>
    rw [tree, Nat.testBit_or, Bool.or_eq_true, ih a ha, ih _ (le_trans ha (Nat.le_add_right _ _)),pow_succ]
    constructor
    · rintro (⟨d,h1,h2,h3,h4⟩|⟨d,h1,h2,h3,h4⟩) <;> exact ⟨d,by omega,by omega,h3,h4⟩
    · rintro ⟨d,h1,h2,h3,h4⟩
      by_cases h : d < a+2^k
      · exact Or.inl ⟨d,h1,h,h3,h4⟩
      · exact Or.inr ⟨d,by omega,by omega,h3,h4⟩

theorem prime_aux {p : ℕ} (hp : 2 ≤ p) (hl : p ≤ 4610820)
    (h : ∀ d, 2 ≤ d → d ≤ 2147 → 2*d ≤ p → ¬ d ∣ p) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp,fun d hd hs => h d hd ?_ ?_⟩
  · have : p.sqrt < 2148 := Nat.sqrt_lt.mpr (by omega)
    omega
  · have := Nat.le_sqrt.mp hs
    have := Nat.mul_le_mul_right d hd
    omega

theorem pair_spec (p : ℕ) : pairs.testBit p = true ↔
    p < 12518 ∧ Nat.Prime p ∧ Nat.Prime (4610820-p) := by
  unfold pairs
  rw [show 1 <<< 12518 = 2^12518 by rw [Nat.shiftLeft_eq,mul_comm, mul_one],
    Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hp : p < 12518
  · have e : (3:ℕ).testBit p = decide (p < 2) := Nat.testBit_two_pow_sub_one 2 p
    simp only [hp, true_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_true,
      Nat.testBit_or,e, Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true,
      Bool.or_eq_true, tree_spec hp 12 2 (by exact Nat.le_refl _), decide_eq_true_eq]
    constructor
    · intro h
      have ha : 2 ≤ p := Nat.le_of_not_gt (fun h' => h (Or.inr h'))
      constructor
      · exact prime_aux ha (by omega) (fun d hd hs he hv =>
          h (.inl ⟨d,hd,by omega,hs,.inl ⟨he,hv⟩⟩))
      · exact prime_aux (by omega) (by omega) (fun d hd hs _ hv =>
          h (.inl ⟨d,hd,by omega,hs,.inr hv⟩))
    · rintro ⟨h1,h2⟩ (⟨d,hd,_,hs,(⟨he,hv⟩|hv)⟩|h)
      · exact Nat.not_prime_of_dvd_of_lt hv hd (by omega) h1
      · exact Nat.not_prime_of_dvd_of_lt hv hd (by omega) h2
      · exact Nat.not_lt_of_le h1.two_le h
  · simp only [hp,false_and]
def bits (v n : ℕ) := (range n).filter fun i => v.testBit i = true

def wt (v : ℕ) : ℕ → ℕ
  | 0 => v % 2
  | k+1 => if v = 0 then 0 else
    wt (v % (1 <<< (1 <<< k))) k + wt (v >>> (1 <<< k)) k

theorem wt_spec (v k : ℕ) : wt v k = (bits v (2^k)).card := by
  have eq (x n : ℕ) : (bits x n).card = ∑ i ∈ range n, if x.testBit i then 1 else 0 := by
    rw [← sum_filter]
    simp [bits]
  rw [eq]
  induction k generalizing v with
  | zero =>
    simp [wt,Nat.testBit_zero]
    split <;> omega
  | succ k ih =>
    rw [wt]
    split
    · subst v
      simp
    · rw [ih,ih,pow_succ,Nat.mul_two,sum_range_add]
      simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      congr 1
      apply sum_congr rfl
      intro i hi
      simp [mem_range.mp hi]

def cut := (range 12518).filter fun p => Nat.Prime p ∧ Nat.Prime (4610820-p)

theorem cut_count : cut.card = 341 := by
  have h : cut = bits pairs (2^14) := by
    ext p
    simp only [cut,bits,mem_filter,mem_range,pair_spec]
    exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩
  rw [h, ← wt_spec]
  exact Eq.refl _
def allPairs := (range (4610820/2)).filter fun p => Nat.Prime p ∧ Nat.Prime (4610820-p)

theorem first : allPairs.filter (fun p => (allPairs.filter (fun q => q < p)).card < 32^2/3) = cut := by
  have spec (x : ℕ) : x ∈ cut ↔ x ∈ allPairs ∧ x < 12518 := by
    simp only [cut,allPairs,mem_filter,mem_range]
    exact ⟨fun h => ⟨⟨by omega,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  ext p
  rw [mem_filter,spec]
  refine and_congr_right fun hp => ?_
  change _ < 341 ↔ _
  rw [← cut_count]
  constructor
  · intro h
    by_contra! hl
    apply (not_le_of_gt h)
    apply card_le_card
    intro q hq
    obtain ⟨hq,hlt⟩ := (spec q).mp hq
    exact mem_filter.mpr ⟨hq,by omega⟩
  · intro hl
    apply card_lt_card
    constructor
    · intro q hq
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      exact (spec q).mpr ⟨hq,by omega⟩
    · intro h
      exact lt_irrefl p (mem_filter.mp (h ((spec p).mpr ⟨hp,hl⟩))).2

abbrev Pt := ℕ × ℕ
def coord (z : Pt) := 2*z.1+64*z.2+1
def grid := range 32 ×ˢ range 32
def reprGrid (A : Finset Pt) (v : ℕ) :=
  ∀ z ∈ grid, z ∈ A ↔ v.testBit (coord z) = true

def pack : ℕ → ℕ
 | 0 => 0
 | k+1 => pack k ||| (pairs >>> (2048*k))

theorem pack_spec (i k : ℕ) : (pack k).testBit i = true ↔
    ∃ j < k, 2048*j+i ∈ cut := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftRight,pair_spec]
    simp only [cut,mem_filter,mem_range]
    constructor
    · rintro (⟨j,hj,he⟩|he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨k,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases h : j = k
      · subst j; exact .inr he
      · exact .inl ⟨j,by omega,he⟩

theorem initial : reprGrid (cut.image (fun p => (p/2 % 32,p/2/32 % 32))) (pack 7) := by
  rintro ⟨x,y⟩ hz
  simp only [grid,mem_product,mem_range] at hz
  rw [mem_image,pack_spec]
  simp only [coord, Prod.mk.injEq]
  constructor
  · rintro ⟨p,hp,hx,hy⟩
    have h := mem_filter.mp hp
    have hl := mem_range.mp h.1
    have odd : p % 2 = 1 := by
      rcases h.2.1.eq_two_or_odd with e|e
      · subst p
        exact False.elim (Nat.not_prime_of_dvd_of_lt (show 2 ∣ 4610820-2 by omega)
          (by omega) (by omega) h.2.2)
      · exact e
    exact ⟨p/2048,by omega,by rwa [show 2048*(p/2048)+(2*x+64*y+1) = p by omega]⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨_,he,by omega,by omega⟩
def rot (v r : ℕ) :=
  let a := v % (1 <<< 2048)
  ((a ||| (a <<< 2048)) >>> r)

theorem rot_spec (v i r : ℕ) (h : r+i < 4096) :
    (rot v r).testBit i = v.testBit ((r+i) % 2048) := by
  simp only [rot,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft,
    show 1 <<< 2048 = 2^2048 by rw [Nat.shiftLeft_eq,one_mul],Nat.testBit_mod_two_pow]
  by_cases hl : r+i < 2048
  · simp [hl,show ¬2048 ≤ r+i by omega, Nat.mod_eq_of_lt hl]
  · simp [hl,show 2048 ≤ r+i by omega,show r+i-2048 < 2048 by omega,
      show (r+i) % 2048 = r+i-2048 by omega]

def col (x : ℕ) := repMask 64 5 <<< (2*x+1)
theorem col_spec (a x y : ℕ) (ha : a < 32) (hx : x < 32) (hy : y < 32) :
    (col a).testBit (coord (x,y)) = decide (x=a) := by
  simp only [col,coord,Nat.testBit_shiftLeft,testBit_repMask 64 (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

def choose (c a b : ℕ) := (c &&& a) ||| (((1 <<< 2048)-1 ^^^ c) &&& b)

theorem choose_spec (c a b i : ℕ) (hi : i < 2048) :
    (choose c a b).testBit i = if c.testBit i then a.testBit i else b.testBit i := by
  simp only [choose,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,hi,decide_true]
  cases c.testBit i <;> simp

def horiz (v a : ℕ) :=
  if a = 0 then choose (col 0) (rot v 62) (rot v 2046)
  else if a = 1 then v else choose (col 31) (rot v 1986) (rot v 2)

theorem horiz_spec (v a x y : ℕ) (ha : a < 3) (hx : x < 32) (hy : y < 32) :
    (horiz v a).testBit (coord (x,y)) =
    v.testBit (coord ((x+32+a-1) % 32,y)) := by
  have hi : coord (x,y) < 2048 := by unfold coord; dsimp; omega
  unfold horiz
  split
  · rw [choose_spec _ _ _ _ hi,col_spec _ _ _ (by omega) hx hy,
      rot_spec _ _ _ (by omega),rot_spec _ _ _ (by omega)]
    simp only [coord,decide_eq_true_eq]
    split <;> congr 1 <;> omega
  · split
    · simp only [coord]; congr 1; omega
    · rw [choose_spec _ _ _ _ hi,col_spec _ _ _ (by omega) hx hy,
        rot_spec _ _ _ (by omega),rot_spec _ _ _ (by omega)]
      simp only [coord,decide_eq_true_eq]
      split <;> congr 1 <;> omega

def moved (v : ℕ) (u : Pt) := rot (horiz v u.1) (64*((31+u.2) % 32))
def dest (z u : Pt) : Pt := ((z.1+32+u.1-1) % 32,(z.2+32+u.2-1) % 32)
def around := (range 3 ×ˢ range 3).erase (1,1)

theorem moved_spec (v : ℕ) {z u : Pt} (hz : z ∈ grid) (hu : u ∈ around) :
    (moved v u).testBit (coord z) = v.testBit (coord (dest z u)) := by
  rcases z with ⟨x,y⟩
  rcases u with ⟨a,b⟩
  simp only [grid,around,mem_erase,mem_product,mem_range] at hz hu
  unfold moved
  rw [rot_spec _ _ _ (by simp only [coord];omega)]
  have he : (64*((31+b) % 32)+coord (x,y)) % 2048 = coord (x,(y+32+b-1) % 32) := by
    simp only [coord];omega
  rw [he,horiz_spec _ _ _ _ hu.2.1 hz.1 (by omega)]
  rfl
def dirs : List Pt := [(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)]

theorem dirs_eq : dirs.toFinset = around := by decide

def tally (v : ℕ) : List Pt → ℕ → ℕ
 | [],j => if j = 0 then (1 <<< 2048)-1 else 0
 | u::us,j => choose (moved v u) (if j = 0 then 0 else tally v us (j-1)) (tally v us j)

theorem small {z : Pt} (hz : z ∈ grid) : coord z < 2048 := by
  simp only [grid,mem_product,mem_range] at hz
  unfold coord
  omega

theorem tally_spec {v : ℕ} {A : Finset Pt} (ha : reprGrid A v) {z : Pt} (hz : z ∈ grid)
    (l : List Pt) (hl : l.Nodup) (hs : l.toFinset ⊆ around) (j : ℕ) :
    (tally v l j).testBit (coord z) = true ↔
    (l.toFinset.filter fun u => dest z u ∈ A).card = j := by
  induction l generalizing j with
  | nil =>
    cases j <;> simp [tally,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,small hz]
  | cons u l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons] at hs
    have hu := hs (mem_insert_self u l.toFinset)
    have hsub : l.toFinset ⊆ around := fun _ h => hs (mem_insert_of_mem h)
    have hg : dest z u ∈ grid := by
      simp only [grid,mem_product,mem_range,dest]; constructor <;> omega
    have hn : u ∉ l.toFinset.filter (fun a => dest z a ∈ A) := by
      simp [hl.1]
    rw [tally,choose_spec _ _ _ _ (small hz),moved_spec _ hz hu,
      List.toFinset_cons,filter_insert]
    simp only [← ha _ hg]
    by_cases h : dest z u ∈ A
    · cases j with
      | zero => simp [h,card_insert_of_notMem hn]
      | succ j => simp [h,card_insert_of_notMem hn,ih hl.2 hsub]
    · simp [h,ih hl.2 hsub]

def step (v : ℕ) := tally v dirs 3 ||| (v &&& tally v dirs 2)

def advance (A : Finset Pt) := grid.filter fun z =>
  let b := (around.filter fun u => dest z u ∈ A).card
  b = 3 ∨ (b = 2 ∧ z ∈ A)

theorem step_spec {v : ℕ} {A : Finset Pt} (ha : reprGrid A v) :
    reprGrid (advance A) (step v) := by
  intro z hz
  have ht := tally_spec ha hz dirs (by decide) (by rw [dirs_eq])
  rw [dirs_eq] at ht
  simp only [advance,mem_filter,hz,true_and,step,Nat.testBit_or,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true,ht,ha z hz,and_comm]
theorem bound {A : Finset Pt} {v : ℕ} (ha : reprGrid A v) (hs : A ⊆ grid) :
    A.card ≤ wt v 11 := by
  rw [wt_spec]
  apply card_le_card_of_injOn coord
  · intro z hz
    exact mem_filter.mpr ⟨mem_range.mpr (small (hs hz)),(ha z (hs hz)).mp hz⟩
  · intro z hz w hw e
    have h := hs hz
    have g := hs hw
    simp only [grid,mem_product,mem_range] at h g
    unfold coord at e
    apply Prod.ext <;> omega

theorem next_grid {A : ℕ → Finset Pt} (hs : ∀ t < 22, A (t+1) = advance (A t))
    {t v : ℕ} (ha : reprGrid (A t) v) (ht : t < 22) {w : ℕ} (e : step v = w) :
    reprGrid (A (t+1)) w := by
  rw [hs t ht,← e]
  exact step_spec ha

def state0 : ℕ := 16162695521222529627661857296797756347477203360374770094860565430982149117186992077900430552055416732894802042765817812967005787929571758787657541772334475710067456985508011984491118665973374219990150613848731835298127437693278492702442791727053456058409168617431706561900068677092437117830626227257809207406816377540732028126333994882615595286477995874177234710041214159506709016330956386010545726667992281557988420207756146159592332241276464661003857709409088416875788923680716472353834517201938746848974375516691008826902129199659686290054575022361810794274570342993487608625679028096745271124808610404968824340616
def state1 : ℕ := 1010153014202981722581639970790320478397320504759983181464584281884611374804794846891204755015873197317817153158292512785872766011196099197442433991418771283953793238444523649000673533039833572736170866099295239180066068471663831049697401906375528279792973499253838201152293870000648640048866193064017669783282210701452201246390424374742933616510080085574065934321067738804953486670102942010798342971129911653914620857767068006059069065768423480351210370817896087033385690018033708801447528844675207744125041516930565965046260118109247165539087095181357114639616269667724775197477603031571848407940431147682523818112
def state2 : ℕ := 4890854270085722900642351922333562873152166221490102842706496358094221806400092665960355409583914086513837637311032354529741498964148349138231114843260682409957146136161662862045108826652202566547339560037270553307104995911762470958954552973036363968699788132508308334578080849501825362050448399831639332946278613234618526177336491917820060553002020701167990460587005381706130888025129865293656849355681720968314952105757529388194425456507763861396883277310654279895905888296831074297334241592485210753364678765745200993810785220599527438137392552386868929727837997933954043995364868723651385108682761480732672
def state3 : ℕ := 20526842752308063494234665454897341000731450258204440672481892738549161106349532902429474511032586824324537007261334946068101281281913678834588363174592815760494923067874674678715279009762235130516712412885530722735867714964910386350467421405238893448042462375637488198991401214766914162282261259889761766643511277255764852915936708423931461971847165263898739891622383591377026280540258679398511829297786731183328352552440912143231239887752413099356016327952386480786890339875357964127307121818301304028178231635411190058269145459133887016510796846627275727270616793551346745591127842666036098205431702739255304
def state4 : ℕ := 979498999422556911494500365249580095525170403551820150682538892247502062190359381809914114408305004315699995400991009799797463637222820440228024223145227854584858215657416996787092574684301905791822414698332326117052750863616281169069846673984579580466779321468247156133370205534673664072551391796897992594750307296870027059438326465286947025129211565452471627669199139022718169485963980792403169799965590944599454996894430951331903836999522576284960049030895184909602248430137589294743519459808111111324691892566542061310093392106805872856775177963660090789388444044806425547923994827699474492882976808
def state5 : ℕ := 4006601880964674733181287515766981701300690269620613709288143610349151879254848607811090958917420914669635177507620730153788889782337795646102987101737003264840122400246055755790092610416911357489351218166233770698037610034702984861315998409593497383843186408270360743349862033956344389425709994585659372009611311152244961193175432456439041366247068706495665818732843385572439220125201279411531677871848761900531315080257544103208522524215304238359195989139619073630653265127555442982247137588495289936963234030259469094235206297033210800016811929400556102718660253423176211169502015877397949071497313211360772136
def state6 : ℕ := 19791450168238778799518450596739382057564939991947825308435017279814347922178524140580530792988572455817827628147424687645230452624746705578019936670817666427222342057123099248221409087618379116877328234977523810852017027024985721047014152834160138199023778006457051444475779242006572942717612035253492046017565323832615520322865118945680582037083681448061794554778393326580600293684453519165574455866686621099083670104484611570383461266081925518003098476499150969434671544176775401154650090940304382724131650421201348568566253387845770881329620206003733638207701188985169029197791588736226574958613887639781769344
def state7 : ℕ := 63386193118999490118753219275739312091577119567710708169105976430308895164175633155638110418968888463548088752891847586789395919685374475837698655231268943846151709235102131386823404919053926341033851604092867538643522459624398246532770554379998500127604215358898816081641071384015026346854291779745040193622210565431480150251101862033158576504950530269510311596362723140429914917166199309415622632087507002600678038943664094790328305185372830051193786274120364028025574145460451341083355238281485910882770273105512810609351311651122327178351438462372550397856690769717658685196365768561018768052523036540611330080
def state8 : ℕ := 4211991369512531116250639160721535147585062665967552913312542241036852472829505619391970432216636907305540342607332922005580899859940298486255778745543934829705743573430998869931035900000457962747313157762791463055721119705066584442894958911039485393392991393190898789891465546415612406952106001352539435702683929002000726192587060269801032975815889088947772372816887326900192508618332536346867100086412164023867528043855193071858199330306434368052103639945370379684775068955924750371313626383521839408384461424905530181813327914701972335160273367377379703081620914890363495861579000620290656898303270372759306400
def state9 : ℕ := 68065749982298226411599663018989718814772621060081330878410911571058300344029132873761256494947911192377437603031826799287642629176751001831563537783456621622357831945119744456265723347231297303587519942710404101266363461699718055919680272617329078242122287641620196789055790939054363067756432820668220126373842215707777472343170039350710436503077685102829486243335936068251200737956480341761130024823482576524971559438889338618402939276007203078526768680404651675228586867326975778176439726292713068172229940565709614196074392715202957028061400024101320944709252813148105462491667871648825876782315934178066038944
def state10 : ℕ := 21038508575792537108363085083803393342745687563710516775655883699103829694246385799929634852498418424206204398071100832322279862626492846159167844163447533584913956573006837291865606400076823163950321245988491125453085111503975237927590789881026139981145730183919909681736494815980543559293562326272469242697079657209757353595926386275799348396079104841821744920482665410329454494151454074948285473200570066306210405817250579159725965212922612598385564990266849429587070218018151687249952527715085366665399805507293334766212067621515255186536130260670521354829924122218648331507676984292265694914198466120397095072
def state11 : ℕ := 80212638784739260291676289891490881449847652612302219065096329619147270450657302104087471633633267485049996852750202580984964141789280552400241050173673091108249724538449660476096122292703794827936458073482884824500206756898921103345300189958572450035802562971082272013190555440245119312210192273949846599749286584162107021903853562816397967463491193717329094256150846709039800137939899472046495182666179114723919290820560871880717006292812105176449766263594745217796791239221769605341595508254404712276109188732012495647563715101903782116606725737561764166147068566650937973683040299711901749764957870423984308384
def state12 : ℕ := 268503920364095172133155579603353128397413713168771728766992805739365022253794597162847066123110736037952844654812596050514732244695139212538913373303654119423287948676191030633432090961795586176270682412836871211392694320541017025194871624449689336952390858429809640770372189444676254357081476719819087826515870058293080629392724118053889555533599667313826608834083035216897683411950083771912750699475597355794337602504706798843350893742944788553832474218567988272898318255100897890009508303327653181780406338968047170167354210678089610853595895168044833398658018449307932250532513204390512713239353603133806739584
def state13 : ℕ := 20715787517661704320995026783474263309622963745250688836268105592393281143798728939087177652908702644945551333430467243121255240235448166283875489249458256603745901843457208284950171975866729257699483548291375786170017930236036572389870993291948430568646010685457988252399403636715637503309035543158096165060601311043341800100835909106996605911592093627829232936248403011782820487869554523822458051724340569337099814851165901413412508873510501486519959699045602114537325675288343465579854663221905773360550066455151689174354584772682105370488303128955375721319517247605234329982667200504685647499287939050746413056
def state14 : ℕ := 253714221488219122370513453816606992769785061515769929896389026470296662080431353524686114240053394710590692236045654578996613466784196287571358566597540553638259777510339212413712195396450322868620370499828421895780920908502431700368612716050488544668972877770981955176857139552111632574435248698520490798169012582894484772719556733123021519464344536923722464118535322927394575714364181748912686576740455633475210791220066589717080241879858188822062398452960947884410625389817769100784281727175777383422804281315845913314290110702227103191172473507788130454822005402477221097667131906814069766026297738567371194368
def state15 : ℕ := 1015104408264111216628459796125962011659578030875591083036784720872156858967523610953750704211022827256094499252387372411619924254364948120385097559346591015832397026385525346934901207656016924364356691356315506834477141367406398864754121830803603245391626994978593174453899941141429001816199013218468075536573921217602356766549963674404923191339631084970214185291348304570175616604082009242326136738958998604158005031203318066833959086380760518607650592843207833587719546511389930151733424290847398230224374334241063192154306936197502965626551117246191381173196076687125355055851429044641836036275087517793566851072
def state16 : ℕ := 16104360178661088751878234595013481274601139618767155862955723281014540653033131928062564039905244207639449066061746616946053016269875960147554602861280257317446536859611644263387590647573962106976786998634619210581980682293688061649044214998638319537546973216018406916381215080232367902148538371307677757655823529007981053342380967938731132875125142534022874101312452446948405811295373163151322364641118870665464248420569944168067606708076292116806159014079934805852139681755750708058301712282469880426261184787740042147222774610462348123043745847864172652409770238342785054407321899268203830251000716369594417152
def state17 : ℕ := 78914350553123316009642861297762518003140416976464424808277201906928369490093525175234854951796328114204700522379865616984502731884308478293556405647638996361708519983002408983300909521173030217093618438843577635792409856415608538431568111851645775287429503735429844420102120474565988779701307559114598236318661107827193176741479062165266414711536732347533054404814872207026059730150940527457153799911510075245962828413742380780124000869217121431164122232451565181388836158495726791535209297949631317688014524217719616270818114026261222108168788820171540448089974719498108465975057075266710786020713891807581175808
def state18 : ℕ := 79207139590520180544524160999587014972150691977777854137244816552192483562642723210489629118524176094476531052333464255876194671977869338891277661183729826307739471412315062718218264044504623361245808565529459266948452232643632467364199985855745691398466154019647971805393961658948483887153854415219290541578161799190612710369568171868716070987897976929528526167845432757354599652680440472732817767951863133629039932298963509863665620634334399440621790484806988750024021296706464815153101294453391751154018087345186197672329506156391538625127614486857914765917024265749744441814364799788199077388406567833272582144
def state19 : ℕ := 331375550535903883523086631499290943866426038818454837145727123302074281713349472683782770613164886843988931538605650715015523269992289209724828870120729277622889030927656171218759522880566574734380481748791377203023770561073541070798221866530987564236428409961378618266675558736829616704489685903146152759411427114274761995438945383318533451630099316153981218739164707674650917391965324633837287192300998533440558244684850268765133067597416533988452197137377048542051607357458387286402873410970196827607276674111918929307246023653764394593481680168284756062024477917343636969647081715544502200061974142948573446144
def state20 : ℕ := 1025686227849226306149880633596217065897130409393609514855371773308467174860121347268115431215350690252587330127114797410144970695438888621636239895361117913608615943934275488649898814281854682134567584368545590478398612688933446580337914522920382721872014914762449789476163520212271971553404418695805108293014125555416216654267789072484638637366071869469276424244723402046286484269633843106407526851310725575652487590968251573620271976387536983692210229015271954147811154220848237130301063193227931880318729093690603087199898146031272832461232567763497821631940945816323769644540600302203342204774714066685281697792
def state21 : ℕ := 1009906439728468978147339896520935998763878208428608876004073923076465837151095429915706638676671194056346925206552435070148821389641748215297394359489818807138219177268793327338374208425055849736237910547454149984421918354345322529096521990497434007716332960908508607172988528996129692815212455405691482367052549617644259715807057014881415972164198532517328225309310625669282138154611247700697617756336873457576594115944512691473839899471253399427978807244373516490421346251890285568692388993488513651452515341405452352934114417819223293343350058361943815237769603944564533415797892592345190380679285880146060378112
def state22 : ℕ := 7459555651181658390350845929043227035947388691565394599132040519861595813393588048562933400156337867423824108395570712991039658056382672886588031167757422559309377449339688839918698268713251531626512867214899173475958409470008376070885644390736277630193226917064520502413004270091793129383023396621039703528252179610444169344485165399298175424396903477998335077545081976100037887051453627594329510744496540830366061990014030848781498206853468787915325003782654747952889257224754949978587136
theorem seed_ok : pack 7 % (1 <<< 2048) = state0 := by exact Eq.refl _
theorem tick0 : step state0 = state1 := by exact Eq.refl _
theorem tick1 : step state1 = state2 := by exact Eq.refl _
theorem tick2 : step state2 = state3 := by exact Eq.refl _
theorem tick3 : step state3 = state4 := by exact Eq.refl _
theorem tick4 : step state4 = state5 := by exact Eq.refl _
theorem tick5 : step state5 = state6 := by exact Eq.refl _
theorem tick6 : step state6 = state7 := by exact Eq.refl _
theorem tick7 : step state7 = state8 := by exact Eq.refl _
theorem tick8 : step state8 = state9 := by exact Eq.refl _
theorem tick9 : step state9 = state10 := by exact Eq.refl _
theorem tick10 : step state10 = state11 := by exact Eq.refl _
theorem tick11 : step state11 = state12 := by exact Eq.refl _
theorem tick12 : step state12 = state13 := by exact Eq.refl _
theorem tick13 : step state13 = state14 := by exact Eq.refl _
theorem tick14 : step state14 = state15 := by exact Eq.refl _
theorem tick15 : step state15 = state16 := by exact Eq.refl _
theorem tick16 : step state16 = state17 := by exact Eq.refl _
theorem tick17 : step state17 = state18 := by exact Eq.refl _
theorem tick18 : step state18 = state19 := by exact Eq.refl _
theorem tick19 : step state19 = state20 := by exact Eq.refl _
theorem tick20 : step state20 = state21 := by exact Eq.refl _
theorem tick21 : step state21 = state22 := by exact Eq.refl _
theorem final_count : wt state22 11 = 35 := by exact Eq.refl _
end Torus

open Torus

theorem Conjectures.Cuts.Refute10c96807877420562d73402f : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let d : ℕ := 2 ^ (Nat.log 2 k + 1)
      let C := (Finset.range (n/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let I := Finset.range d
      let G := I ×ˢ I
      let D := ((Finset.range 3) ×ˢ (Finset.range 3)).erase (1,1)
      ∃ A : ℕ → Finset (ℕ × ℕ),
        A 0 = (C.filter (fun p => (C.filter (fun q => q < p)).card < d^2/3)).image
          (fun p => (p/2 % d,p/2/d % d)) ∧
        (∀ t < k, A (t+1) = G.filter (fun x =>
          let b := (D.filter (fun u => ((x.1+d+u.1-1) % d,(x.2+d+u.2-1) % d) ∈ A t)).card
          b = 3 ∨ (b = 2 ∧ x ∈ A t))) ∧ 2*k ≤ (A k).card) := by
  intro hyp
  specialize hyp 4610820 (by omega) ⟨2305410,by omega⟩
  have hk : Nat.log 2 4610820 = 22 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hd : Nat.log 2 22 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  rw [hk] at hyp
  dsimp only at hyp
  rw [hd] at hyp
  rw [show (2:ℕ)^(4+1) = 32 by rfl] at hyp
  change ∃ A : ℕ → Finset Pt,
    A 0 = (allPairs.filter (fun p => (allPairs.filter (fun q => q < p)).card < 32^2/3)).image
      (fun p => (p/2 % 32,p/2/32 % 32)) ∧
    (∀ t < 22, A (t+1) = advance (A t)) ∧ 2*22 ≤ (A 22).card at hyp
  obtain ⟨A,h0,hs,hc⟩ := hyp
  have a0 : reprGrid (A 0) state0 := by
    rw [h0,first,← seed_ok]
    intro z hz
    rw [show 1 <<< 2048 = 2^2048 by rw [Nat.shiftLeft_eq,one_mul],Nat.testBit_mod_two_pow,
      decide_eq_true (small hz),Bool.true_and]
    exact initial z hz
  have a1 : reprGrid (A 1) state1 := next_grid hs a0 (by omega) tick0
  have a2 : reprGrid (A 2) state2 := next_grid hs a1 (by omega) tick1
  have a3 : reprGrid (A 3) state3 := next_grid hs a2 (by omega) tick2
  have a4 : reprGrid (A 4) state4 := next_grid hs a3 (by omega) tick3
  have a5 : reprGrid (A 5) state5 := next_grid hs a4 (by omega) tick4
  have a6 : reprGrid (A 6) state6 := next_grid hs a5 (by omega) tick5
  have a7 : reprGrid (A 7) state7 := next_grid hs a6 (by omega) tick6
  have a8 : reprGrid (A 8) state8 := next_grid hs a7 (by omega) tick7
  have a9 : reprGrid (A 9) state9 := next_grid hs a8 (by omega) tick8
  have a10 : reprGrid (A 10) state10 := next_grid hs a9 (by omega) tick9
  have a11 : reprGrid (A 11) state11 := next_grid hs a10 (by omega) tick10
  have a12 : reprGrid (A 12) state12 := next_grid hs a11 (by omega) tick11
  have a13 : reprGrid (A 13) state13 := next_grid hs a12 (by omega) tick12
  have a14 : reprGrid (A 14) state14 := next_grid hs a13 (by omega) tick13
  have a15 : reprGrid (A 15) state15 := next_grid hs a14 (by omega) tick14
  have a16 : reprGrid (A 16) state16 := next_grid hs a15 (by omega) tick15
  have a17 : reprGrid (A 17) state17 := next_grid hs a16 (by omega) tick16
  have a18 : reprGrid (A 18) state18 := next_grid hs a17 (by omega) tick17
  have a19 : reprGrid (A 19) state19 := next_grid hs a18 (by omega) tick18
  have a20 : reprGrid (A 20) state20 := next_grid hs a19 (by omega) tick19
  have a21 : reprGrid (A 21) state21 := next_grid hs a20 (by omega) tick20
  have a22 : reprGrid (A 22) state22 := next_grid hs a21 (by omega) tick21
  have hsub : A 22 ⊆ grid := by
    rw [show A 22 = advance (A 21) from hs 21 (by omega)]
    exact Finset.filter_subset _ _
  have h := bound a22 hsub
  rw [final_count] at h
  omega
