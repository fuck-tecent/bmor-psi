import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Models
/-! The table contains signed endpoint derivatives. It is regenerated
inside the kernel by the recurrence for the reciprocal polynomial. -/
namespace Disc35.Spline
open Model Grid Integrals

set_option maxHeartbeats 4000000 in
structure Jet where
  z : ℕ
  k : ℕ
  c : ℤ
  deriving DecidableEq, BEq

set_option maxHeartbeats 4000000 in
noncomputable def pulse (z : ℕ) (k : ℕ) (t : ℝ) :=
  if 2*(z:ℝ) < t then dp k (t-2*z) else 0
set_option maxHeartbeats 4000000 in
noncomputable def value (x : Jet) (t : ℝ) := (x.c:ℝ) * pulse x.z x.k t
set_option maxHeartbeats 4000000 in
noncomputable def eval (s : List Jet) (t : ℝ) := listSum (fun x => value x t) s

set_option maxHeartbeats 4000000 in
def coeffStep (v : ℤ) : ℤ → List ℤ → List ℤ
  | b, [] => [b]
  | b, a::p => (b+v*a) :: coeffStep v (-2*a) p

set_option maxHeartbeats 4000000 in
def coeff (c t : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => coeffStep (↑c-2*(t:ℤ)) (2*(c:ℤ)^n) (coeff c t n)

set_option maxHeartbeats 4000000 in
noncomputable def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::p => a + x*horner x p

set_option maxHeartbeats 4000000 in
theorem horner_step (x : ℝ) (v b : ℤ) (p : List ℤ) :
    horner x (coeffStep v b p) = b + (v-2*x)*horner x p := by
  induction p generalizing b with
  | nil => simp [coeffStep, horner]
  | cons a p ih =>
    rw [coeffStep, horner, ih, horner]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
theorem horner_coeff (c t n : ℕ) (x : ℝ) (hx : x+(t:ℝ) ≠ 0) :
    horner x (coeff c t n) = numerator n c (x+t) := by
  apply mul_right_cancel₀ hx
  rw [numerator_mul]
  induction n with
  | zero => simp [horner,coeff]
  | succ n ih =>
    rw [coeff,horner_step]
    push_cast
    rw [add_mul,mul_assoc _ (horner _ _),ih,pow_succ,pow_succ]
    ring

set_option maxHeartbeats 4000000 in
def derivs (z : ℕ) (sg : ℤ) : ℕ → List ℤ → List Jet
  | _, [] => []
  | k, a::p => ⟨z,k,sg*a*k.factorial⟩ :: derivs z sg (k+1) p

set_option maxHeartbeats 4000000 in
theorem eval_derivs (z : ℕ) (sg : ℤ) (k : ℕ) (p : List ℤ) (x : ℝ) :
    eval (derivs z sg k p) x =
      if 2*(z:ℝ) < x then sg * (x-2*z)^k * horner (x-2*z) p else 0 := by
  induction p generalizing k with
  | nil => simp [derivs,eval,horner]
  | cons a p ih =>
    rw [derivs, show ∀ j s, eval (j::s) x = value j x + eval s x from fun _ _ => rfl,
      ih,horner,value,pulse]
    dsimp
    split
    · unfold dp
      push_cast
      have hf : (k.factorial:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · ring

set_option maxHeartbeats 4000000 in
theorem eval_append (s r : List Jet) (x : ℝ) : eval (s++r) x = eval s x + eval r x := by
  induction s with
  | nil => simp [eval]
  | cons a s ih =>
    simp only [List.cons_append,show ∀ j l, eval (j::l) x = value j x + eval l x from fun _ _ => rfl, ih,add_assoc]

set_option maxHeartbeats 4000000 in
def degree : ℕ → ℕ
  | 0 => 12
  | 1 => 10
  | 2 => 8
  | 3 => 8
  | 4 => 8
  | 5 => 8
  | 6 => 6
  | 7 => 6
  | 8 => 6
  | 9 => 6
  | 10 => 6
  | 11 => 12
  | 12 => 12
  | 13 => 10
  | _ => 2
set_option maxHeartbeats 4000000 in
def table : ℕ → List Jet
  | 0 => [⟨0, 0, 22906490880⟩, ⟨0, 1, -7635480576⟩, ⟨0, 2, 5090140160⟩, ⟨0, 3, -5088337920⟩, ⟨0, 4, 6768230400⟩, ⟨0, 5, -11150622720⟩, ⟨0, 6, 21392916480⟩, ⟨0, 7, -44466831360⟩, ⟨0, 8, 91328348160⟩, ⟨0, 9, -164985569280⟩, ⟨0, 10, 222953472000⟩, ⟨0, 11, -163499212800⟩, ⟨1, 0, -13743894528⟩, ⟨1, 1, 2748788736⟩, ⟨1, 2, -1099407360⟩, ⟨1, 3, 660725760⟩, ⟨1, 4, -518848512⟩, ⟨1, 5, 596705280⟩, ⟨1, 6, -171048960⟩, ⟨1, 7, 3509452800⟩, ⟨1, 8, 10734796800⟩, ⟨1, 9, 46077050880⟩, ⟨1, 10, 104044953600⟩, ⟨1, 11, 163499212800⟩]
  | 1 => [⟨0, 0, 12383472640⟩, ⟨0, 1, -2476692480⟩, ⟨0, 2, 990658560⟩, ⟨0, 3, -594247680⟩, ⟨0, 4, 474365952⟩, ⟨0, 5, -468172800⟩, ⟨0, 6, 530841600⟩, ⟨0, 7, -619315200⟩, ⟨0, 8, 619315200⟩, ⟨0, 9, -371589120⟩, ⟨1, 0, -8845337600⟩, ⟨1, 1, 1263621120⟩, ⟨1, 2, -361021440⟩, ⟨1, 3, 154828800⟩, ⟨1, 4, -87736320⟩, ⟨1, 5, 67092480⟩, ⟨1, 6, -35389440⟩, ⟨1, 7, 123863040⟩, ⟨1, 8, 123863040⟩, ⟨1, 9, 371589120⟩]
  | 2 => [⟨0, 0, 613566720⟩, ⟨0, 1, -87652096⟩, ⟨0, 2, 25041408⟩, ⟨0, 3, -10719744⟩, ⟨0, 4, 6064128⟩, ⟨0, 5, -4085760⟩, ⟨0, 6, 2764800⟩, ⟨0, 7, -1290240⟩, ⟨1, 0, -477218560⟩, ⟨1, 1, 53024512⟩, ⟨1, 2, -11781632⟩, ⟨1, 3, 3936768⟩, ⟨1, 4, -1701888⟩, ⟨1, 5, 1136640⟩, ⟨1, 6, -184320⟩, ⟨1, 7, 1290240⟩]
  | 3 => [⟨0, 0, 2844444416⟩, ⟨0, 1, -316049152⟩, ⟨0, 2, 70231552⟩, ⟨0, 3, -23400960⟩, ⟨0, 4, 10352640⟩, ⟨0, 5, -5560320⟩, ⟨0, 6, 3133440⟩, ⟨0, 7, -1290240⟩, ⟨1, 0, -2327272704⟩, ⟨1, 1, 211570432⟩, ⟨1, 2, -38466048⟩, ⟨1, 3, 10498560⟩, ⟨1, 4, -3778560⟩, ⟨1, 5, 1873920⟩, ⟨1, 6, -552960⟩, ⟨1, 7, 1290240⟩]
  | 4 => [⟨0, 0, 10006846720⟩, ⟨0, 1, -909713152⟩, ⟨0, 2, 165401088⟩, ⟨0, 3, -45101568⟩, ⟨0, 4, 16361472⟩, ⟨0, 5, -7280640⟩, ⟨0, 6, 3502080⟩, ⟨0, 7, -1290240⟩, ⟨1, 0, -8467331840⟩, ⟨1, 1, 651333376⟩, ⟨1, 2, -100204032⟩, ⟨1, 3, 23130624⟩, ⟨1, 4, -7084032⟩, ⟨1, 5, 2856960⟩, ⟨1, 6, -921600⟩, ⟨1, 7, 1290240⟩]
  | 5 => [⟨0, 0, 29061692160⟩, ⟨0, 1, -2235514624⟩, ⟨0, 2, 343924224⟩, ⟨0, 3, -79360512⟩, ⟨0, 4, 24385536⟩, ⟨0, 5, -9246720⟩, ⟨0, 6, 3870720⟩, ⟨0, 7, -1290240⟩, ⟨1, 0, -25186799872⟩, ⟨1, 1, 1679120128⟩, ⟨1, 2, -223881728⟩, ⟨1, 3, 44782080⟩, ⟨1, 4, -11913216⟩, ⟨1, 5, 4085760⟩, ⟨1, 6, -1290240⟩, ⟨1, 7, 1290240⟩]
  | 6 => [⟨0, 0, 71582784⟩, ⟨0, 1, -4772160⟩, ⟨0, 2, 636160⟩, ⟨0, 3, -126720⟩, ⟨0, 4, 32256⟩, ⟨0, 5, -7680⟩, ⟨1, 0, -63161280⟩, ⟨1, 1, 3715392⟩, ⟨1, 2, -436992⟩, ⟨1, 3, 77568⟩, ⟨1, 4, -16896⟩, ⟨1, 5, 7680⟩]
  | 7 => [⟨0, 0, 128046016⟩, ⟨0, 1, -7532096⟩, ⟨0, 2, 886016⟩, ⟨0, 3, -155904⟩, ⟨0, 4, 35328⟩, ⟨0, 5, -7680⟩, ⟨1, 0, -114567488⟩, ⟨1, 1, 6029888⟩, ⟨1, 2, -634624⟩, ⟨1, 3, 100608⟩, ⟨1, 4, -19968⟩, ⟨1, 5, 7680⟩]
  | 8 => [⟨0, 0, 215578944⟩, ⟨0, 1, -11346240⟩, ⟨0, 2, 1194240⟩, ⟨0, 3, -188160⟩, ⟨0, 4, 38400⟩, ⟨0, 5, -7680⟩, ⟨1, 0, -195047616⟩, ⟨1, 1, 9288000⟩, ⟨1, 2, -884480⟩, ⟨1, 3, 126720⟩, ⟨1, 4, -23040⟩, ⟨1, 5, 7680⟩]
  | 9 => [⟨0, 0, 345538752⟩, ⟨0, 1, -16454208⟩, ⟨0, 2, 1566976⟩, ⟨0, 3, -223488⟩, ⟨0, 4, 41472⟩, ⟨0, 5, -7680⟩, ⟨1, 0, -315491904⟩, ⟨1, 1, 13717056⟩, ⟨1, 2, -1192704⟩, ⟨1, 3, 155904⟩, ⟨1, 4, -26112⟩, ⟨1, 5, 7680⟩]
  | 10 => [⟨0, 0, 531764800⟩, ⟨0, 1, -23120192⟩, ⟨0, 2, 2010368⟩, ⟨0, 3, -261888⟩, ⟨0, 4, 44544⟩, ⟨0, 5, -7680⟩, ⟨1, 0, -489223616⟩, ⟨1, 1, 19568960⟩, ⟨1, 2, -1565440⟩, ⟨1, 3, 188160⟩, ⟨1, 4, -29184⟩, ⟨1, 5, 7680⟩]
  | 11 => [⟨0, 0, 129050670139271974912⟩, ⟨0, 1, -5162026092282843136⟩, ⟨0, 2, 412960779687895040⟩, ⟨0, 3, -49553114071326720⟩, ⟨0, 4, 7925229014581248⟩, ⟨0, 5, -1580686820474880⟩, ⟨0, 6, 374279357399040⟩, ⟨0, 7, -99712740556800⟩, ⟨0, 8, 27670177382400⟩, ⟨0, 9, -7135997460480⟩, ⟨0, 10, 1441765785600⟩, ⟨0, 11, -163499212800⟩, ⟨6, 0, -87196398742751334400⟩, ⟨6, 1, 2356659907431141376⟩, ⟨6, 2, -127386138445783040⟩, ⟨6, 3, 10330078449131520⟩, ⟨6, 4, -1114556293939200⟩, ⟨6, 5, 153560973803520⟩, ⟨6, 6, -21465644728320⟩, ⟨6, 7, 7497202728960⟩, ⟨6, 8, 1242428866560⟩, ⟨6, 9, 1606751354880⟩, ⟨6, 10, 520224768000⟩, ⟨6, 11, 163499212800⟩]
  | 12 => [⟨0, 0, 9936929364812185415680⟩, ⟨0, 1, -268565616820820094976⟩, ⟨0, 2, 14517009417160663040⟩, ⟨0, 3, -1176998204793937920⟩, ⟨0, 4, 127186436353228800⟩, ⟨0, 5, -17137033762897920⟩, ⟨0, 6, 2739838724997120⟩, ⟨0, 7, -492254718197760⟩, ⟨0, 8, 91937258864640⟩, ⟨0, 9, -15920364257280⟩, ⟨0, 10, 2155216896000⟩, ⟨0, 11, -163499212800⟩, ⟨9, 0, -6684843390873652006912⟩, ⟨9, 1, 121542635151190798336⟩, ⟨9, 2, -4419697910830653440⟩, ⟨9, 3, 241112516483604480⟩, ⟨9, 4, -17497370760511488⟩, ⟨9, 5, 1624523388026880⟩, ⟨9, 6, -150890374103040⟩, ⟨9, 7, 36757802188800⟩, ⟨9, 8, 4405395456000⟩, ⟨9, 9, 3613332602880⟩, ⟨9, 10, 787768934400⟩, ⟨9, 11, 163499212800⟩]
  | 13 => [⟨0, 0, 11257702586000000000⟩, ⟨0, 1, -204685501200000000⟩, ⟨0, 2, 7443108480000000⟩, ⟨0, 3, -405986688000000⟩, ⟨0, 4, 29524838400000⟩, ⟨0, 5, -2682316800000⟩, ⟨0, 6, 290856960000⟩, ⟨0, 7, -35610624000⟩, ⟨0, 8, 4335206400⟩, ⟨0, 9, -371589120⟩, ⟨5, 0, -9525748342000000000⟩, ⟨5, 1, 146549974800000000⟩, ⟨5, 2, -4509229440000000⟩, ⟨5, 3, 208119168000000⟩, ⟨5, 4, -12806092800000⟩, ⟨5, 5, 986572800000⟩, ⟨5, 6, -89579520000⟩, ⟨5, 7, 10838016000⟩, ⟨5, 8, -619315200⟩, ⟨5, 9, 371589120⟩]
  | _ => []

set_option maxHeartbeats 4000000 in
def jets (i : ℕ) :=
  let c := right i + left i
  derivs 0 1 0 (coeff c (left i) (degree i)) ++
    derivs (width i) (-1) 0 (coeff c (right i) (degree i))

set_option maxHeartbeats 4000000 in
def big (i : ℕ) := (right i + left i)^degree i
set_option maxHeartbeats 4000000 in
def small (i : ℕ) := big i - (right i - left i)^degree i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem table_ok (i : ℕ) (hi : i < 14) :
    table i = jets i ∧ Even (degree i) ∧ 0 < degree i ∧ 0 < small i := by
  have hh : (List.range 14).all (fun j => decide (table j = jets j) &&
      (degree j % 2 == 0) && 0 < degree j && 0 < small j) = true := by decide +kernel
  have h := List.all_eq_true.mp hh i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1,Nat.even_iff.mpr h.1.1.2,h.1.2,h.2⟩

set_option maxHeartbeats 4000000 in
theorem jet_polynomial (i : ℕ) (hi : i < 14) (t : ℝ) :
    eval (table i) t = if 0 < t ∧ t ≤ 2*(width i:ℝ) then
      numerator (degree i) ((right i:ℝ)+left i) ((left i:ℝ)+t) else 0 := by
  rw [(table_ok i hi).1,jets]
  rw [eval_append,eval_derivs,eval_derivs]
  simp only [Nat.cast_zero,mul_zero,sub_zero,pow_zero,Int.cast_one,Int.cast_neg,one_mul]
  have hl : (0:ℝ) < left i := by exact_mod_cast left_pos i
  have hr : (right i:ℝ) = left i + 2*(width i:ℝ) := by simp [right]
  by_cases ht : 0 < t
  · rw [ite_eq_left ht,horner_coeff _ _ _ _ (by linarith),Nat.cast_add,add_comm t]
    by_cases hw : 2*(width i:ℝ) < t
    · rw [ite_eq_left hw,horner_coeff _ _ _ _ (by linarith),
        show t-2*(width i:ℝ)+right i = (left i:ℝ)+t by linarith, Nat.cast_add,
        ite_eq_right (by exact fun h => hw.not_ge h.2)]
      ring
    rw [ite_eq_right hw,ite_eq_left (And.intro ht (le_of_not_gt hw)),add_zero]
  have hw : ¬2*(width i:ℝ) < t := by push Not at ht ⊢; linarith [Nat.cast_nonneg (α:=ℝ) (width i)]
  simp [ht,hw]

set_option maxHeartbeats 4000000 in
structure Encl (a b : ℕ) (x y : ℝ) : Prop where
  ap : 0 < a
  bp : 0 < b
  nn : 0 ≤ x
  lo : y ≤ a*x
  hi : b*x ≤ y

set_option maxHeartbeats 4000000 in
theorem Encl.pos {a b : ℕ} {x y : ℝ} (e : Encl a b x y) : 0 ≤ y :=
  (mul_nonneg (Nat.cast_nonneg _) e.nn).trans e.hi

set_option maxHeartbeats 4000000 in
theorem band_bound (i : ℕ) (hi : i < 14) (t : ℝ) :
    Encl (big i) (small i) (band i t) (eval (table i) t) := by
  obtain ⟨_,he,hd,hb⟩ := table_ok i hi
  have hl := left_pos i
  have ha : 0 < big i := by unfold big; positivity
  rw [jet_polynomial i hi,band]
  split
  · next h =>
      have hl' : (0:ℝ) < left i := by exact_mod_cast hl
      have hh : (left i:ℝ)+t ≤ right i := by
        simp only [right,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        linarith [h.2]
      obtain ⟨_,h1,h2⟩ := reciprocal hl' (by linarith [h.1] : (left i:ℝ) ≤ left i+t) hh he hd
      have hb' : (small i:ℝ) = ((right i:ℝ)+left i)^degree i -
          ((right i:ℝ)-left i)^degree i := by
        unfold small at hb ⊢
        rw [Nat.cast_sub (by omega),big,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_sub (by simp [right])]
      have ha' : (big i:ℝ) = ((right i:ℝ)+left i)^degree i := by simp [big]
      rw [← ha'] at h1
      rw [← hb'] at h2
      refine ⟨ha,hb,one_div_nonneg.mpr (by linarith [h.1]),?_,?_⟩
      · rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp h1
      · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h2
  · exact ⟨ha,hb,le_rfl,by simp,by simp⟩

end Disc35.Spline
