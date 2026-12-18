import Conjectures.Erdos.P364.Arithmetic
import Conjectures.Erdos.P364.Large
import Conjectures.Erdos.P364.Panels
import Conjectures.Erdos.P364.Search
import Conjectures.Erdos.P364.SideA
import Conjectures.Erdos.P364.SideB
import Conjectures.Erdos.P364.SideC
import Conjectures.Erdos.P364.Threshold

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- HighAll.lean -/
section
namespace BealWork.Sieve
open BealWork.Triples

theorem all_high : Covered 65536 262144 :=
  (highLower.join highStrip).join (highBand.join highEnd)

theorem all_sparse : Swept 8192 65536 :=
  ((band8192.join band8960).join (band9984.join band11520)).join
    ((band13312.join band16384).join (band20480.join (band28672.join band40960)))

theorem small_odd_part {n : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n) :
    oddPart n < 8192 := by
  obtain ⟨A,hA,ha⟩ := square_cube (by omega : 0 < n) ht.2.1
  have hb := fine_square_bound hn he ht ha
  by_contra! h
  rcases lt_or_ge (oddPart n) 65536 with h1|h1
  · exact sparse_sound hn he ht ha hA h (all_sparse _ h h1)
  have hu : oddPart n < 262144 := by
    by_contra! h2
    have hh : 2^54 ≤ A*oddPart n^3 :=
      (show 2^54 ≤ (262144:ℕ)^3 by decide).trans
        ((Nat.pow_le_pow_left h2 3).trans (Nat.le_mul_of_pos_left _ hA))
    exact hb.not_ge hh
  exact checkB_sound hn he ht (squarefree_oddPart n) h ha hb (all_high _ h1 hu)

end BealWork.Sieve
end

/- TightBox.lean -/
section
namespace BealWork.Triples
open Real BealWork.Lattice

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma odd_tight {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hb : ¬2 ∣ oddPart n) :
    n * oddPart n^3 < 2^107 := by
  have hp := oddPart_pos n
  have hn' : 0 < n := by omega
  have lh : log n + 3 * log (oddPart n) < 107 * log 2 := by
    by_cases hl : 27.4 ≤ log n
    · have hr : Regular n := ⟨hl,by
        rw [simple_eq_one ht.2.1,Nat.cast_one,log_one]
        linarith⟩
      by_cases hm : n.factorization 2 = 2
      · simpa only [ite_eq_left hm] using log_tight_regular hn he hr ht
      have h := split_two hn ha
      rw [Nat.prime_two.dvd_iff_one_le_factorization hp.ne'] at hb
      have h2 := two_center hn he
      have hw := BealWork.Cover.Fine.weighted_tight hn he hr ht
      rw [ite_eq_right hm] at hw
      have hj := weight_scalar n
      unfold logWeight at hw hj
      have ht' : log 2 ≤ log (extraPart n) := by
        rcases (show n.factorization 2 = 4 ∨ 5 ≤ n.factorization 2 by omega) with e|e
        · exact log_four_extra hn he e
        linarith only [log_five_extra hn he e,log_two_gt_d9]
      linarith only [hw,hj,weight_odd ht.2.1,log_natCast_nonneg (thirdPart n),ht',log_two_gt_d9]
    linarith only [log_small hn ht.2.1 hl,log_two_gt_d9]
  have h : ((n * (oddPart n)^3 : ℕ):ℝ) < 2^107 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num at lh ⊢
    exact lh
  exact_mod_cast h

def precise (b : ℕ) : ℕ :=
  (if 3 ∣ b ∧ 6 ≤ b then 2^98 else if ¬2 ∣ b then 2^107 else 2^108) / b^3 + 1

lemma precise_bound {n A : ℕ} (hn : 1 < n) (he : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) : n+1 ≤ precise (oddPart n) := by
  have hp := oddPart_pos n
  unfold precise
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  split_ifs with h g
  · have hd : 3 ∣ n := by
      rw [ha]
      exact dvd_mul_of_dvd_right (dvd_pow h.1 (by decide : 3 ≠ 0)) _
    have hu := Nat.pow_le_pow_left (div_three_bound hn he ht ha hd h.2).le 2
    calc
      _ = (A*oddPart n^3)^2 := by rw [mul_pow,sq (oddPart n^3),← mul_assoc,← ha]
      _ ≤ (2^49)^2 := hu
      _ = 2^98 := by decide
  · exact (fine_height hn he ht).le
  · exact (odd_tight hn he ht ha g).le

lemma precise_top (b : ℕ) : precise b < (2^55)^2 := by
  unfold precise
  refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) _) ?_
  split_ifs <;> decide

structure MiniBox (b D E : ℕ) (a x c : ℤ) (t v : O (b:ℤ)) : Prop extends Box b D E a x c t v where
  small : b < 8192
  tight : D^2*E^3 ≤ precise b

def MiniCover : Prop := ∀ (b D E : ℕ) (a x c : ℤ) (t v : O (b : ℤ)),
    MiniBox b D E a x c t v → center D E ∈ centers

lemma MiniBox.le104 {b D E : ℕ} {a x c : ℤ} {t v : O (b:ℤ)}
    (h : MiniBox b D E a x c t v) : a ≤ 104 := by
  have hs : (b:ℤ) < 8192 := by exact_mod_cast h.small
  have := h.shape.reduced_bound
  by_contra! hm
  nlinarith

theorem viaMini (h : MiniCover) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) := by
  rintro ⟨m,hl,hc,hr⟩
  obtain ⟨hm,h4⟩ := parity hl hc hr
  let n := m+1
  have ht : Triple n := ⟨by simpa [n] using hl, hc, hr⟩
  have hn : 1 < n := by dsimp [n]; omega
  obtain ⟨A,hA,ha⟩ := square_cube (by omega : 0 < n) ht.2.1
  obtain ⟨D,hD,hd⟩ := square_cube (by omega : 0 < n+1) ht.2.2
  obtain ⟨a,x,c,t,v,H⟩ := box_exists hA (oddPart_pos n) hD (oddPart_pos (n+1))
    (squarefree_oddPart n) (by rw [← ha]; exact h4) (by rw [← ha]; exact hd)
    ((fine_square_bound hn h4 ht ha).le.trans (by decide))
  have htight := precise_bound hn h4 ht ha
  rw [hd] at htight
  have hmem := h _ _ _ _ _ _ _ _ ⟨H,BealWork.Sieve.small_odd_part hn h4 ht,htight⟩
  rw [center,← hd,Nat.add_sub_cancel] at hmem
  exact exclude_table n hmem ht.1

end BealWork.Triples
end

/- Tiny.lean -/
section
namespace BealWork.Triples
open BealWork.Sieve BealWork.Lattice

def lowLimit (e b : ℕ) := 2^e / b^3 + 1

def Tests (b D E : ℕ) : Prop :=
  TwoShape b D E ∧
    ((ModOne D E ∧ D^2*E^3 ≤ lowLimit 99 b) ∨
    (b % 3 = 1 ∧ ModTwo D E) ∨
    (b % 3 = 2 ∧ (ModZero D E ∨ D^2*E^3 ≤ lowLimit 90 b)))

lemma to_tests {n A D E : ℕ} (hn : 1 < n) (h4 : 4 ∣ n) (ht : Triple n)
    (ha : n = A^2 * oddPart n^3) (hd : n+1=D^2*E^3) : Tests (oddPart n) D E := by
  have hp := oddPart_pos n
  have hl {e : ℕ} (h : n * oddPart n^3 < 2^e) : D^2*E^3 ≤ lowLimit e (oddPart n) := by
    rw [← hd,lowLimit]
    exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by positivity)).mpr h.le) 1
  have hc := saving3 hn h4 ht
  refine ⟨twoShape h4 ha hd,?_⟩
  rcases at_three hn ht ha hd with ⟨h,g⟩|h|⟨h,g⟩
  · exact .inl ⟨g,hl (hc.1 h)⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h,g.imp_right (fun k => hl (hc.2 k))⟩)

structure Tiny (cap b D E : ℕ) (a x c : ℤ) (t v : O (b:ℤ)) : Prop extends MiniBox b D E a x c t v where
  stopB : b < cap
  rules : Tests b D E

def TinyCover (cap : ℕ) : Prop := ∀ (b D E : ℕ) (a x c : ℤ) (t v : O (b : ℤ)),
    Tiny cap b D E a x c t v → center D E ∈ centers

theorem viaTiny {cap : ℕ} (hc : 1024 ≤ cap) (hs : Screened cap 8192) (h : TinyCover cap) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) := by
  rintro ⟨m,hl,hc',hr⟩
  obtain ⟨hm,h4⟩ := parity hl hc' hr
  let n := m+1
  have ht : Triple n := ⟨by simpa [n] using hl, hc', hr⟩
  have hn : 1 < n := by dsimp [n]; omega
  obtain ⟨A,hA,ha⟩ := square_cube (by omega : 0 < n) ht.2.1
  obtain ⟨D,hD,hd⟩ := square_cube (by omega : 0 < n+1) ht.2.2
  obtain ⟨a,x,c,t,v,H⟩ := box_exists hA (oddPart_pos n) hD (oddPart_pos (n+1))
    (squarefree_oddPart n) (by rw [← ha]; exact h4) (by rw [← ha]; exact hd)
    ((fine_square_bound hn h4 ht ha).le.trans (by decide))
  have htight := precise_bound hn h4 ht ha
  rw [hd] at htight
  have hb := small_odd_part hn h4 ht
  have hsmall : oddPart n < cap := by
    by_contra! he
    exact Wheel.screen_sound hn h4 ht ha hA (hc.trans he) (hs _ he hb)
  have hmem := h _ _ _ _ _ _ _ _ ⟨⟨H,hb,htight⟩,hsmall,to_tests hn h4 ht ha hd⟩
  rw [center,← hd,Nat.add_sub_cancel] at hmem
  exact exclude_table n hmem ht.1


end BealWork.Triples
end

/- LinkShort.lean -/
section
namespace BealWork.Packed
open BealWork.Triples BealWork.Cone BealWork.Lattice

variable {cap b D E : ℕ} {a x c : ℤ} {t v : O (b : ℤ)}

lemma left_short (z : Tiny cap b D E a x c t v)
    (hb : sufficient (estimate b)) (h : D ≤ E) :
    Short true (estimate b) D := by
  obtain ⟨hs,h1,h0⟩ := hb
  have ht {r : ℕ} (hr : D^2*E^3 ≤ r^5) : D ≤ r := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Nat.zero_le _)
    rw [show 5=2+3 from rfl,pow_add]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)) hr
  refine ⟨z.dpos,ht (z.tight.trans hs),z.rules.1.1,?_⟩
  rcases z.rules.2 with ⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩
  · exact .inl ⟨hp.1,ht (hq.trans h1)⟩
  · exact .inr (.inl ⟨hp,hq.1⟩)
  · exact .inr (.inr ⟨hp,hq.imp (fun e => e.1) (fun e => ht (e.trans h0))⟩)

lemma right_short (z : Tiny cap b D E a x c t v)
    (hb : sufficient (estimate b)) (h : E ≤ D) :
    Short false (estimate b) E := by
  obtain ⟨hs,h1,h0⟩ := hb
  have ht {r : ℕ} (hr : D^2*E^3 ≤ r^5) : E ≤ r := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Nat.zero_le _)
    rw [show 5=2+3 from rfl,pow_add]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)) hr
  refine ⟨z.epos,ht (z.tight.trans hs),z.rules.1.2,?_⟩
  rcases z.rules.2 with ⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq⟩
  · exact .inl ⟨hp.2,ht (hq.trans h1)⟩
  · exact .inr (.inl ⟨hp,hq.2⟩)
  · exact .inr (.inr ⟨hp,hq.imp (fun e => e.2) (fun e => ht (e.trans h0))⟩)

lemma norm_lin {e : ℕ} {u r s : O (b:ℤ)} {j k z : ℤ}
    (he : Cone.Signed s (lin u r j k)) (hn : s.norm = a^e*z) :
    (lin u r j k).norm = a^e*z := by
  rw [← hn]
  rcases he with h|h <;> simp [h]

lemma cap_ineq (z : Tiny cap b D E a x c t v) (hb : sufficient (estimate b)) :
    (D:ℤ)^2 * (E:ℤ)^3 ≤ ((estimate b).m:ℤ)^5 := by
  exact_mod_cast le_trans z.tight (show precise b ≤ (estimate b).m^5 from hb.1)

lemma unit_ineq (z : Tiny cap b D E a x c t v) :
    (D:ℤ)^2 * (E:ℤ)^3 < (2^55)^2 := by
  exact_mod_cast z.tight.trans_lt (precise_top b)

lemma nonzero_of_norm {s : O (b:ℤ)} {e m : ℕ} (ha : 1 ≤ a) (hm : 0 < m) (hn : s.norm = a^e*m) :
    s ≠ 0 := by
  intro h
  have h' : 0 < s.norm := by rw [hn]; positivity
  simp [h] at h'

end BealWork.Packed
end

/- LinkPanels.lean -/
section
namespace BealWork.Packed
open BealWork.Triples BealWork.Cone BealWork.Lattice

variable {cap b D E : ℕ} {a x c : ℤ} {t v u w l r : O (b : ℤ)}

lemma consequence {T : Batch} {d : Bool} {P Q : Prop}
    (h : T.Detects d P) (h' : P → Q) : T.Detects d Q :=
  fun hn => h (mt h' hn)

set_option maxHeartbeats 1600000 in
lemma three_detect (z : Tiny cap b D E a x c t v) (hb : sufficient (estimate b))
    (h : D ≤ E) (plan : Plan) (g : Adjacent a x 3 u w) (ht : Represents t u w)
    (f : Adjacent a x 2 l r) (hv : Represents v l r) :
    ((threePanel a (estimate b) u w l r).job plan).Detects true (center D E ∈ centers) := by
  obtain ⟨p,q,hp,hq,hpc,hs⟩ := ht
  obtain ⟨j,k,hj,hk,hc,hl⟩ := hv
  have hshort := left_short z hb h
  have hm := norm_eval_rep z.shape g hs z.normT
  have hn := norm_eval_rep z.shape f hl z.normV
  have hu := lin_mem g.hu g.hv p q
  have h1 := norm_lin hs z.normT
  have h2 := norm_lin hl z.normV
  have he := three_sheet z.shape g f p q
  have h3 := signed_unit z.apos hs hl z.form (third_eval z.shape hu f j k)
  have h4 := boxed_three (by positivity) z.shape f hu h1 h2 (unit_ineq z)
  have pt : Pin (threePanel a (estimate b) u w l r) p q j k D := by
    refine ⟨hpc,hshort,hm,f.positive z.shape,hj,hk,hc,?_,?_,?_,?_⟩
    · change (D:ℤ)^2 * (normForm a 2 l r).eval j k ≤ ((estimate b).m:ℤ)^3
      rw [hn]
      apply lower_three (by positivity) (by positivity) _ (cap_ineq z hb)
      exact_mod_cast hshort.top
    · change fits b 3 D ((normForm a 2 l r).eval j k) = true
      simpa only [fits,product,hn,Int.toNat_natCast,decide_eq_true_eq] using z.stop
    · change unitValue (((threeSheet a u w l r).eval p q).eval j k)
      rwa [he]
    · change ((threeSheet a u w l r).eval p q).Boxed (2^55) j k
      rwa [he]
  refine consequence (pt.job (g.positive z.shape) plan hp hq) ?_
  change accept b 3 D ((normForm a 2 l r).eval j k) = true → _
  have hcen : 0 < center D E ∧ 4 ∣ center D E ∧ b^3 ∣ center D E := ⟨z.positive,z.even,z.third⟩
  have hz : product 3 D E - 1 = center D E := by simp [product,center]
  simp only [hn,accept,hz,ite_eq_left hcen,decide_eq_true_eq,imp_self]

set_option maxHeartbeats 1600000 in
lemma two_detect (z : Tiny cap b D E a x c t v) (hb : sufficient (estimate b))
    (h : E ≤ D) (plan : Plan) (g : Adjacent a x 2 u w) (hv : Represents v u w)
    (f : Adjacent a x 3 l r) (ht : Represents t l r) :
    ((twoPanel a (estimate b) u w l r).job plan).Detects false (center D E ∈ centers) := by
  obtain ⟨p,q,hp,hq,hpc,hs⟩ := hv
  obtain ⟨j,k,hj,hk,hc,hl⟩ := ht
  have hshort := right_short z hb h
  have hm := norm_eval_rep z.shape g hs z.normV
  have hn := norm_eval_rep z.shape f hl z.normT
  have hu := lin_mem g.hu g.hv p q
  have h1 := norm_lin hs z.normV
  have h2 := norm_lin hl z.normT
  have he := two_sheet z.shape g f p q
  have h3 := signed_unit z.apos hl hs z.form (second_eval z.shape hu f j k)
  have h4 := boxed_two (by positivity) z.shape f hu h1 h2 (unit_ineq z)
  have pt : Pin (twoPanel a (estimate b) u w l r) p q j k E := by
    refine ⟨hpc,hshort,hm,f.positive z.shape,hj,hk,hc,?_,?_,?_,?_⟩
    · change (E:ℤ)^2 * (normForm a 3 l r).eval j k ≤ ((estimate b).m:ℤ)^3
      rw [hn]
      apply lower_two (by positivity) (by positivity) _ (by rw [mul_comm];exact cap_ineq z hb)
      exact_mod_cast hshort.top
    · change fits b 2 E ((normForm a 3 l r).eval j k) = true
      have hz : E^3*D^2 ≤ limit b := by rw [mul_comm]; exact z.stop
      simpa only [fits,product,hn,Int.toNat_natCast,decide_eq_true_eq] using hz
    · change unitValue (((twoSheet a u w l r).eval p q).eval j k)
      rwa [he]
    · change ((twoSheet a u w l r).eval p q).Boxed (2^55) j k
      rwa [he]
  refine consequence (pt.job (g.positive z.shape) plan hp hq) ?_
  change accept b 2 E ((normForm a 3 l r).eval j k) = true → _
  have hcen : 0 < center D E ∧ 4 ∣ center D E ∧ b^3 ∣ center D E := ⟨z.positive,z.even,z.third⟩
  have hz : product 2 E D - 1 = center D E := by simp [product,center,mul_comm]
  simp only [hn,accept,hz,ite_eq_left hcen,decide_eq_true_eq,imp_self]

end BealWork.Packed
end

/- Connect.lean -/
section
namespace BealWork.Packed
open BealWork.Triples BealWork.Cone BealWork.Lattice

variable {cap b D E : ℕ} {a x c : ℤ} {t v : O (b:ℤ)}

def direction (D E : ℕ) := decide (D ≤ E)

lemma lattice_detects (z : Tiny cap b D E a x c t v) (plan : Plan) :
    (latticeJob plan (direction D E) b a x).Detects (direction D E) (center D E ∈ centers) := by
  unfold latticeJob
  dsimp only
  apply Batch.Detects.guard
  intro hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  have ft := checked_fan (gauss_inside 64 (genThree_inside b a x)) hp.1.1
  have fv := checked_fan (gauss_inside 64 (genTwo_inside b a x)) hp.1.2
  have ht := nonzero_of_norm z.apos z.dpos z.normT
  have hv := nonzero_of_norm z.apos z.epos z.normV
  unfold direction
  by_cases hd : D ≤ E
  · rw [decide_eq_true hd,ite_eq_left rfl]
    unfold allPanels
    dsimp only [ite_eq_left rfl]
    apply around_detects z.shape ft z.cube z.primT ht
    intro u w g hw
    apply around_detects z.shape fv z.square z.primV hv
    exact fun l r f hr => three_detect z hp.2 hd plan g hw f hr
  rw [decide_eq_false hd,ite_eq_right (by decide : ¬false=true)]
  unfold allPanels
  dsimp only [Bool.false_eq_true,↓reduceIte]
  apply around_detects z.shape fv z.square z.primV hv
  intro u w g hw
  apply around_detects z.shape ft z.cube z.primT ht
  exact fun l r f hr => two_detect z hp.2 (le_of_not_ge hd) plan g hw f hr

def ShapeSolved (b a x : ℕ) : Prop :=
  ∀ d : Bool, ∃ plan, inspect plan d b a x = true

lemma shape_done {a x : ℕ} (z : Tiny cap b D E a x c t v) (hh : ShapeSolved b a x) :
    center D E ∈ centers := by
  obtain ⟨pl,h⟩ := hh (direction D E)
  exact (lattice_detects z pl).conclude (pl.sound _) h

end BealWork.Packed
end

/- Tables.lean -/
section
namespace BealWork.Packed
open BealWork.Triples BealWork.Lattice BealWork.Cone BealWork.Sieve

lemma table_nat {cap b D E a x c : ℕ} {t v : O (b:ℤ)}
    (hcap : cap ≤ 1536) (h : Table cap) (z : Tiny cap b D E a x c t v) :
    center D E ∈ centers := by
  have ha : 1 ≤ a := by exact_mod_cast z.apos
  have hxa : 2*x ≤ a := by exact_mod_cast z.shape.right
  have hc : a ≤ c := by exact_mod_cast z.shape.ordered
  have hd : a*c = b+x^2 := by
    have hk := sub_eq_iff_eq_add.mp z.shape.discr
    exact_mod_cast hk
  have hb := z.stopB
  have hlast : c < ceilC cap a x := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [mul_comm,hd]
    omega
  have hu : a ≤ 45 := by
    have := z.shape.reduced_bound
    have h1 : (b:ℤ) < 1536 := by omega
    by_contra! he
    have h2 : (46:ℤ) ≤ a := by omega
    nlinarith
  have h0 : shapeIndex a x c = b := by rw [shapeIndex,hd,Nat.add_sub_cancel]
  have hg : good (shapeIndex a x c) a x c := by rw [h0]; exact good_of_shape z.bfree z.shape
  apply h (direction D E) a ha hu x hxa c hc hlast hg (center D E ∈ centers)
  intro t
  rw [h0]
  exact lattice_detects z t

theorem table_complete {cap : ℕ} (hc : cap ≤ 1536) (h : Table cap) : TinyCover cap := by
  intro b D E a x c t v z
  have h1 := z.apos
  have h2 := z.shape.left
  have h3 := z.shape.ordered
  obtain ⟨a',ha⟩ : ∃ n : ℕ, a = ↑n := ⟨a.toNat,by omega⟩
  obtain ⟨x',hx⟩ : ∃ n : ℕ, x = ↑n := ⟨x.toNat,by omega⟩
  obtain ⟨c',hc'⟩ : ∃ n : ℕ, c = ↑n := ⟨c.toNat,by omega⟩
  subst a x c
  exact table_nat hc h z

theorem viaTable (h : Table 1536) (hs : Screened 1536 8192) :
    ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) :=
  viaTiny (by decide) hs (table_complete (le_refl _) h)

end BealWork.Packed
end
