import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjProfile
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta

/- ProjMixed -/
section SourceProjMixed

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

abbrev Label := ZPoint → ℂ
abbrev Multiplier := ℕ → ZPoint → ZPoint → ℝ

def wt (A : Finset ZPoint) (a : Label) : ℝ := ∑ v ∈ A, ‖a v‖^2

def bilinear (A B : Finset ZPoint) (a b : Label) (q : ℕ) : ℝ :=
  ∑ v ∈ A, ∑ w ∈ B, (conj (a v)*b w).re * kernel q (det v w)

def mixed (I : Finset ℕ) (A B : Finset ZPoint) (a b : Label) (G : Multiplier) : ℝ :=
  ∑ v ∈ A, ∑ w ∈ B, ∑ q ∈ I, ((conj (a v)*b w).re * kernel q (det v w)) * G q v w

variable {I : Finset ℕ} {A B : Finset ZPoint} {q : ℕ} {D M : ℝ}

lemma wt_nonneg (A : Finset ZPoint) (a : Label) : 0 ≤ wt A a := by
  unfold wt
  positivity

lemma wt_mono {A B : Finset ZPoint} (h : A ⊆ B) (a : Label) : wt A a ≤ wt B a :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

lemma bilinear_le [NeZero q] (ha : ∀ v ∈ A, prim v) (hb : ∀ w ∈ B, prim w)
    (a b : Label) : |bilinear A B a b q| ≤ kform A a q + kform B b q := by
  let P := packet A (red q) a
  let R := packet B (red q) b
  have ht : Top R := packet_top (fun v hv => (hb v hv).red_primitive q) _
  have he : bilinear A B a b q =
      (pavg (fun x => R x * packet A (red q) (fun v => conj (a v)) x)).re := by
    rw [ht.against_packet (fun v hv => (ha v hv).red_primitive q)]
    unfold bilinear R packet
    rw [Complex.re_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [mul_sum,Complex.re_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [atom_eq ((ha v hv).red_primitive q),term_swap,term_full _ _ (red_cross v w q).symm,
      ← mul_assoc,Complex.re_mul_ofReal]
  rw [he]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  have hc := mul_avg_cs ht.toLayer (packet A (red q) (fun v => conj (a v)))
  have hp : energy (packet A (red q) (fun v => conj (a v))) = energy P := by
    simp only [energy,P,← conj_packet,Complex.norm_conj]
  rw [hp] at hc
  rw [kform_packet ha,kform_packet hb]
  change _ ≤ energy P + energy R
  nlinarith only [hc,energy_nonneg P,energy_nonneg R,sq_nonneg (energy P-energy R)]

lemma mixed_swap (I : Finset ℕ) (A B : Finset ZPoint) (a b : Label) (G : Multiplier) :
    mixed I A B a b G = mixed I B A b a (fun q w v => G q v w) := by
  unfold mixed
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => sum_congr rfl fun q _ => ?_
  have he : (conj (a v) * b w).re = (conj (b w) * a v).re := by
    simp [Complex.mul_re]; ring
  rw [he,det_swap v w,kernel_neg]

lemma mixed_const (I : Finset ℕ) (A B : Finset ZPoint) (a b : Label) (c : ℕ → ℝ) :
    mixed I A B a b (fun q _ _ => c q) = ∑ q ∈ I, bilinear A B a b q * c q := by
  unfold mixed bilinear
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

structure Window (I : Finset ℕ) (A B : Finset ZPoint) (D : ℝ) : Prop where
  pos : 0 ≤ D
  indices : ∀ q ∈ I, 0 < q
  left : ∀ v ∈ A, prim v
  right : ∀ w ∈ B, prim w
  boundL : DirectBound I A D
  boundR : DirectBound I B D

lemma Window.swap (h : Window I A B D) : Window I B A D :=
  ⟨h.pos,h.indices,h.right,h.left,h.boundR,h.boundL⟩

lemma DirectBound.subset (h : DirectBound I A D) {C : Finset ZPoint} (hc : C ⊆ A)
    (hd : 0 ≤ D) (hi : ∀ q ∈ I, 0 < q) (ha : ∀ v ∈ A, prim v) : DirectBound I C D := by
  apply DualBound.direct _ hd hi (fun v hv => ha v (hc hv))
  intro F hF
  exact le_trans (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => sq_nonneg _))
    (h.dual hd hi ha F hF)

lemma Window.subleft (h : Window I A B D) {C : Finset ZPoint} (hc : C ⊆ A) :
    Window I C B D :=
  ⟨h.pos,h.indices,(fun v hv => h.left v (hc hv)),h.right,
    h.boundL.subset hc h.pos h.indices h.left,h.boundR⟩

lemma Window.constant (h : Window I A B D) (a b : Label) (c : ℕ → ℝ)
    (hm : 0 ≤ M) (hc : ∀ q ∈ I, |c q| ≤ M) :
    |mixed I A B a b (fun q _ _ => c q)| ≤ M * D * (wt A a + wt B b) := by
  rw [mixed_const]
  calc
    _ ≤ ∑ q ∈ I, M * (kform A a q + kform B b q) := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun q hq => ?_)
      have : NeZero q := ⟨(h.indices q hq).ne'⟩
      rw [abs_mul,mul_comm]
      exact mul_le_mul (hc q hq) (bilinear_le h.left h.right a b) (abs_nonneg _) hm
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,mul_assoc,mul_add D]
      exact mul_le_mul_of_nonneg_left (add_le_add (h.boundL a) (h.boundR b)) hm

end

end WangSieve

end SourceProjMixed

/- ProjControls -/
section SourceProjControls

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

def Controls (I : Finset ℕ) (A B : Finset ZPoint) (G : Multiplier) (C : ℝ) : Prop :=
  ∀ a b : Label, |mixed I A B a b G| ≤ C * (wt A a + wt B b)

def scaled (a : Label) (X : ZPoint → ℝ) : Label := fun v => (X v:ℂ) * a v

variable {I : Finset ℕ} {A B : Finset ZPoint} {G : Multiplier} {C : ℝ}

lemma scaled_le (a : Label) {X : ZPoint → ℝ} (h : ∀ v ∈ A, |X v| ≤ 8) :
    wt A (scaled a X) ≤ 64 * wt A a := by
  unfold wt
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  simp only [scaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_trans (pow_le_pow_left₀ (abs_nonneg _) (h v hv) 2)
    (by norm_num)) (sq_nonneg _)

lemma Controls.scale (h : Controls I A B G C) (hc : 0 ≤ C)
    {X Y : ZPoint → ℝ} (hx : ∀ v ∈ A, |X v| ≤ 8) (hy : ∀ w ∈ B, |Y w| ≤ 8) :
    Controls I A B (fun q v w => G q v w * (X v * Y w)) (64*C) := by
  intro a b
  have he : mixed I A B a b (fun q v w => G q v w * (X v*Y w)) =
      mixed I A B (scaled a X) (scaled b Y) G := by
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => sum_congr rfl fun q _ => ?_
    simp only [scaled,map_mul,Complex.conj_ofReal]
    rw [mul_mul_mul_comm (X v : ℂ) (conj (a v)) (Y w : ℂ),← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  rw [he]
  refine le_trans (h _ _) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (scaled_le a hx) (scaled_le b hy)) hc)
    (le_of_eq (by ring))

lemma Controls.swap (h : Controls I A B G C) :
    Controls I B A (fun q w v => G q v w) C := by
  intro b a
  rw [← mixed_swap,add_comm]
  exact h a b

lemma controls_left {X : ZPoint → ℝ} {l r : ℝ} (hlr : l ≤ r) (hr : r-l ≤ 2)
    (hx : ∀ v ∈ A, l ≤ X v ∧ X v ≤ r)
    (F H : ℝ → Multiplier) (hc : 0 ≤ C)
    (hd : ∀ v ∈ A, ∀ w ∈ B, ∀ q ∈ I, ∀ t, l ≤ t → t ≤ r →
      HasDerivAt (fun y => F y q v w) (H t q v w) t)
    (h0 : Controls I A B (F l) C)
    (h1 : ∀ U ⊆ A, ∀ t, l ≤ t → t ≤ r → Controls I U B (H t) (64*C)) :
    Controls I A B (fun q v w => F (X v) q v w) (129*C) := by
  intro a b
  let G := fun (J : ℝ → Multiplier) v t => ∑ w ∈ B, ∑ q ∈ I,
    ((conj (a v)*b w).re * kernel q (det v w)) * J t q v w
  have hpos : 0 ≤ wt A a + wt B b := add_nonneg (wt_nonneg _ _) (wt_nonneg _ _)
  have hh := variation_anchor A X (G F) (G H) hlr
    (show 0 ≤ 64*C*(wt A a + wt B b) from mul_nonneg (by positivity) hpos) hx (by
      intro v hv t ht ht'
      exact HasDerivAt.fun_sum fun w hw => HasDerivAt.fun_sum fun q hq =>
        (hd v hv w hw q hq t ht ht').const_mul _) (h0 a b) (by
      intro U hu t ht ht'
      exact le_trans (h1 U hu t ht ht' a b)
        (mul_le_mul_of_nonneg_left (add_le_add_left (wt_mono hu a) _) (by positivity)))
  refine le_trans hh ?_
  have hhi := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 64*C*(wt A a + wt B b) from mul_nonneg (by positivity) hpos)
  linarith

lemma controls_right {Y : ZPoint → ℝ} {l r : ℝ} (hlr : l ≤ r) (hr : r-l ≤ 2)
    (hy : ∀ w ∈ B, l ≤ Y w ∧ Y w ≤ r)
    (F H : ℝ → Multiplier) (hc : 0 ≤ C)
    (hd : ∀ v ∈ A, ∀ w ∈ B, ∀ q ∈ I, ∀ t, l ≤ t → t ≤ r →
      HasDerivAt (fun y => F y q v w) (H t q v w) t)
    (h0 : Controls I A B (F l) C)
    (h1 : ∀ U ⊆ B, ∀ t, l ≤ t → t ≤ r → Controls I A U (H t) (64*C)) :
    Controls I A B (fun q v w => F (Y w) q v w) (129*C) := by
  exact (controls_left (I := I) (B := A) hlr hr hy
    (fun t q w v => F t q v w) (fun t q w v => H t q v w) hc
    (fun w hw v hv => hd v hv w hw) h0.swap
    (fun U hu t hl ht => (h1 U hu t hl ht).swap)).swap

end

end WangSieve

end SourceProjControls

/- ProjSep -/
section SourceProjSep

namespace WangSieve

open Finset
open scoped Classical

noncomputable section

abbrev Series (k : ℕ) (I : Finset ℕ) (M : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ q ∈ I, Profile k M (F q)

variable {I : Finset ℕ} {A B : Finset ZPoint} {D M : ℝ} {k : ℕ} {F : ℕ → ℝ → ℝ}

lemma series_lower (h : Series (k+1) I M F) : Series k I M F := by
  intro q hq
  have he := h q hq
  rw [Profile] at he
  exact he.1

lemma series_deriv (h : Series (k+1) I M F) :
    ∃ G, Series k I M G ∧ ∀ q ∈ I, ∀ x, 1 ≤ x → x ≤ 16 → HasDerivAt (F q) (G q x) x := by
  have ht : ∀ q ∈ I, ∃ G, Profile k M G ∧
      ∀ x, 1 ≤ x → x ≤ 16 → HasDerivAt (F q) (G x) x := by
    intro q hq
    have he := h q hq
    rw [Profile] at he
    exact he.2
  let G := fun q => if hq : q ∈ I then Classical.choose (ht q hq) else (fun _ => 0)
  refine ⟨G,?_,?_⟩
  · intro q hq
    simp only [G,dite_eq_left hq]
    exact (Classical.choose_spec (ht q hq)).1
  · intro q hq
    simp only [G,dite_eq_left hq]
    exact (Classical.choose_spec (ht q hq)).2

def sepCost (k : ℕ) (M D : ℝ) : ℝ := 129^k * (M*D)

lemma sepCost_succ (k : ℕ) (M D : ℝ) :
    sepCost (k+1) M D = 129 * sepCost k M D := by
  unfold sepCost
  rw [pow_succ',mul_assoc]

lemma sepCost_nonneg (k : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) : 0 ≤ sepCost k M D := by
  unfold sepCost
  positivity

lemma in_profile {x y u v : ℝ} (hx : 1 ≤ x ∧ x ≤ 2) (hy : 1 ≤ y ∧ y ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 2 ≤ v ∧ v ≤ 4) :
    1 ≤ x*y*(v-u) ∧ x*y*(v-u) ≤ 16 := by
  have ha : 1 ≤ v-u := by linarith
  have hb : v-u ≤ 4 := by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hx.1 hy.1) ha,?_⟩
  have hxy : x*y ≤ 4 := by nlinarith
  exact le_trans (mul_le_mul hxy hb (by linarith) (by norm_num)) (by norm_num)

lemma in_scale {x u v : ℝ} (hx : 1 ≤ x ∧ x ≤ 2) (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 2 ≤ v ∧ v ≤ 4) : |x*(v-u)| ≤ 8 := by
  rw [abs_le]
  constructor <;> nlinarith

lemma Window.subright (h : Window I A B D) {C : Finset ZPoint} (hc : C ⊆ B) :
    Window I A C D := (h.swap.subleft hc).swap

lemma Window.const_profile (h : Window I A B D) (hm : 0 ≤ M)
    (hf : Series 0 I M F) {x : ℝ} (hx : 1 ≤ x ∧ x ≤ 16) :
    Controls I A B (fun q _ _ => F q x) (sepCost 0 M D) := by
  intro a b
  simp only [sepCost,pow_zero,one_mul]
  exact h.constant a b _ hm fun q hq => hf q hq _ hx.1 hx.2

lemma Window.sepY (h : Window I A B D) (hm : 0 ≤ M) (hf : Series 1 I M F)
    {x u v : ℝ} {Y : ZPoint → ℝ}
    (hx : 1 ≤ x ∧ x ≤ 2) (hy : ∀ w ∈ B, 1 ≤ Y w ∧ Y w ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 2 ≤ v ∧ v ≤ 4) :
    Controls I A B (fun q _ w => F q (x*Y w*(v-u))) (sepCost 1 M D) := by
  obtain ⟨G,hg,hd⟩ := series_deriv hf
  rw [sepCost_succ]
  refine controls_right (by norm_num) (by norm_num) hy
    (fun t q _ _ => F q (x*t*(v-u))) (fun t q _ _ => G q (x*t*(v-u)) * (1 * (x*(v-u))))
    (sepCost_nonneg _ hm h.pos) ?_ ?_ ?_
  · intro i _ j _ q hq t ht ht'
    obtain ⟨h1,h2⟩ := in_profile hx ⟨ht,ht'⟩ hu hv
    have he : HasDerivAt (fun z => x*z*(v-u)) (1 * (x*(v-u))) t := by
      simpa using ((hasDerivAt_id' t).const_mul x).mul_const (v-u)
    exact (hd q hq _ h1 h2).comp t he
  · exact h.const_profile hm (series_lower hf) (in_profile hx ⟨le_rfl,by norm_num⟩ hu hv)
  · intro S hs t ht ht'
    exact ((h.subright hs).const_profile hm hg (in_profile hx ⟨ht,ht'⟩ hu hv)).scale
      (sepCost_nonneg _ hm h.pos) (X := fun _ => 1) (Y := fun _ => x*(v-u))
      (fun _ _ => by norm_num) (fun _ _ => in_scale hx hu hv)

lemma Window.sepX (h : Window I A B D) (hm : 0 ≤ M) (hf : Series 2 I M F)
    {u v : ℝ} {X Y : ZPoint → ℝ}
    (hx : ∀ i ∈ A, 1 ≤ X i ∧ X i ≤ 2) (hy : ∀ j ∈ B, 1 ≤ Y j ∧ Y j ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 2 ≤ v ∧ v ≤ 4) :
    Controls I A B (fun q i j => F q (X i*Y j*(v-u))) (sepCost 2 M D) := by
  obtain ⟨G,hg,hd⟩ := series_deriv hf
  rw [sepCost_succ]
  refine controls_left (by norm_num) (by norm_num) hx
    (fun t q _ j => F q (t*Y j*(v-u))) (fun t q _ j => G q (t*Y j*(v-u)) * (1 * (Y j*(v-u))))
    (sepCost_nonneg _ hm h.pos) ?_ ?_ ?_
  · intro i _ j hj q hq t ht ht'
    obtain ⟨h1,h2⟩ := in_profile ⟨ht,ht'⟩ (hy j hj) hu hv
    have he : HasDerivAt (fun z => z*Y j*(v-u)) (1 * (Y j*(v-u))) t := by
      simpa using ((hasDerivAt_id' t).mul_const (Y j)).mul_const (v-u)
    exact (hd q hq _ h1 h2).comp t he
  · exact h.sepY hm (series_lower hf) ⟨le_rfl,by norm_num⟩ hy hu hv
  · intro S hs t ht ht'
    exact ((h.subleft hs).sepY hm hg ⟨ht,ht'⟩ hy hu hv).scale
      (sepCost_nonneg _ hm h.pos) (X := fun _ => 1) (Y := fun j => Y j*(v-u))
      (fun _ _ => by norm_num) (fun j hj => in_scale (hy j hj) hu hv)

end

end WangSieve

end SourceProjSep

/- ProjSeparation -/
section SourceProjSeparation

namespace WangSieve

open Finset
open scoped Classical

noncomputable section

variable {I : Finset ℕ} {A B : Finset ZPoint} {D M : ℝ} {F : ℕ → ℝ → ℝ}

lemma Window.sepV (h : Window I A B D) (hm : 0 ≤ M) (hf : Series 3 I M F)
    {u : ℝ} {X Y V : ZPoint → ℝ}
    (hx : ∀ i ∈ A, 1 ≤ X i ∧ X i ≤ 2) (hy : ∀ j ∈ B, 1 ≤ Y j ∧ Y j ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : ∀ j ∈ B, 2 ≤ V j ∧ V j ≤ 4) :
    Controls I A B (fun q i j => F q (X i*Y j*(V j-u))) (sepCost 3 M D) := by
  obtain ⟨G,hg,hd⟩ := series_deriv hf
  rw [sepCost_succ]
  refine controls_right (by norm_num) (by norm_num) hv
    (fun t q i j => F q (X i*Y j*(t-u))) (fun t q i j => G q (X i*Y j*(t-u)) * (X i*Y j))
    (sepCost_nonneg _ hm h.pos) ?_ ?_ ?_
  · intro i hi j hj q hq t ht ht'
    obtain ⟨h1,h2⟩ := in_profile (hx i hi) (hy j hj) hu ⟨ht,ht'⟩
    have he : HasDerivAt (fun z => X i*Y j*(z-u)) (X i*Y j) t := by
      simpa using ((hasDerivAt_id' t).sub_const u).const_mul (X i*Y j)
    exact (hd q hq _ h1 h2).comp t he
  · exact h.sepX hm (series_lower hf) hx hy hu ⟨le_rfl,by norm_num⟩
  · intro S hs t ht ht'
    exact ((h.subright hs).sepX hm hg hx (fun j hj => hy j (hs hj)) hu ⟨ht,ht'⟩).scale
      (sepCost_nonneg _ hm h.pos) (X := X) (Y := Y)
      (fun i hi => by rw [abs_le]; constructor <;> linarith [hx i hi])
      (fun j hj => by rw [abs_le]; constructor <;> linarith [hy j (hs hj)])

lemma Window.separate (h : Window I A B D) (hm : 0 ≤ M)
    (hf : ∀ q ∈ I, LittleProfile M (F q))
    {X Y U V : ZPoint → ℝ}
    (hx : ∀ i ∈ A, 1 ≤ X i ∧ X i ≤ 2) (hy : ∀ j ∈ B, 1 ≤ Y j ∧ Y j ≤ 2)
    (hu : ∀ i ∈ A, 0 ≤ U i ∧ U i ≤ 1) (hv : ∀ j ∈ B, 2 ≤ V j ∧ V j ≤ 4) :
    Controls I A B (fun q i j => F q (X i*Y j*(V j-U i))) (sepCost 4 M D) := by
  have h4 : Series 4 I M F := fun q hq => (hf q hq).four
  obtain ⟨G,hg,hd⟩ := series_deriv h4
  rw [sepCost_succ]
  refine controls_left (by norm_num) (by norm_num) hu
    (fun t q i j => F q (X i*Y j*(V j-t))) (fun t q i j => G q (X i*Y j*(V j-t)) * (-X i*Y j))
    (sepCost_nonneg _ hm h.pos) ?_ ?_ ?_
  · intro i hi j hj q hq t ht ht'
    obtain ⟨h1,h2⟩ := in_profile (hx i hi) (hy j hj) ⟨ht,ht'⟩ (hv j hj)
    have he : HasDerivAt (fun z => X i*Y j*(V j-z)) (-X i*Y j) t := by
      simpa using ((hasDerivAt_id' t).const_sub (V j)).const_mul (X i*Y j)
    exact (hd q hq _ h1 h2).comp t he
  · exact h.sepV hm (series_lower h4) hx hy ⟨le_rfl,by norm_num⟩ hv
  · intro S hs t ht ht'
    exact ((h.subleft hs).sepV hm hg (fun i hi => hx i (hs hi)) hy ⟨ht,ht'⟩ hv).scale
      (sepCost_nonneg _ hm h.pos) (X := fun i => -X i) (Y := Y)
      (fun i hi => by rw [abs_neg,abs_le]; constructor <;> linarith [hx i (hs hi)])
      (fun j hj => by rw [abs_le]; constructor <;> linarith [hy j hj])

end

end WangSieve

end SourceProjSeparation

/- ProjCells -/
section SourceProjCells

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

structure Frame (A : Finset ZPoint) (X S : ZPoint → ℝ) : Prop where
  radial : ∀ v ∈ A, 1 ≤ X v ∧ X v ≤ 2
  product : ∀ v ∈ A, ∀ w ∈ A, |(det v w:ℝ)| = X v * X w * |S w - S v|

def cell (S : ZPoint → ℝ) (U : ℝ) (v : ZPoint) : ℤ := ⌊S v / U⌋

def boxAt (A : Finset ZPoint) (c : ZPoint → ℤ) (i : ℤ) : Finset ZPoint :=
  A.filter fun v => c v = i

def close (i j : ℤ) : Prop := i-1 ≤ j ∧ j ≤ i+1

def shell (i j : ℤ) : Prop := close (i/2) (j/2) ∧ ¬close i j

variable {A B : Finset ZPoint} {X S : ZPoint → ℝ} {N U : ℝ} {i j : ℤ} {v w : ZPoint}

lemma cell_lower (S : ZPoint → ℝ) (U : ℝ) (v : ZPoint) :
    (cell S U v:ℝ) ≤ S v/U := Int.floor_le _

lemma cell_upper (S : ZPoint → ℝ) (U : ℝ) (v : ZPoint) :
    S v/U < (cell S U v:ℝ) + 1 := Int.lt_floor_add_one _

lemma cell_double (S : ZPoint → ℝ) (U : ℝ) (v : ZPoint) :
    cell S (2*U) v = cell S U v / 2 := by
  unfold cell
  rw [mul_comm (2:ℝ),← div_div]
  simpa using Int.floor_div_natCast (S v/U) 2

lemma shell_gap (h : shell i j) : (i+2 ≤ j ∧ j ≤ i+3) ∨ (j+2 ≤ i ∧ i ≤ j+3) := by
  unfold shell close at h
  omega

lemma close_double (h : close i j) : close (i/2) (j/2) := by
  unfold close at *
  omega

lemma boxAt_subset (A : Finset ZPoint) (c : ZPoint → ℤ) (i : ℤ) : boxAt A c i ⊆ A :=
  filter_subset _ _

lemma cell_spacing (h : close (cell S U v) (cell S U w)) (hu : 0 < U) :
    |S w - S v| ≤ 2*U := by
  have h1 : (cell S U v:ℝ)-1 ≤ (cell S U w:ℝ) := by exact_mod_cast h.1
  have h2 : (cell S U w:ℝ) ≤ (cell S U v:ℝ)+1 := by exact_mod_cast h.2
  rw [← div_le_iff₀ hu,← abs_of_pos hu,← abs_div]
  rw [sub_div,abs_le]
  constructor <;> linarith [cell_lower S U v,cell_upper S U v,cell_lower S U w,cell_upper S U w]

lemma cell_close_of_spacing (hu : 0 < U) (h : |S w - S v| ≤ U) :
    close (cell S U v) (cell S U w) := by
  have h1 := (div_le_one hu).mpr h
  rw [← abs_of_pos hu,← abs_div,sub_div,abs_le] at h1
  have h2 : (cell S U v:ℝ) < (cell S U w:ℝ)+2 := by
    linarith [cell_lower S U v,cell_upper S U w]
  have h3 : (cell S U w:ℝ) < (cell S U v:ℝ)+2 := by
    linarith [cell_lower S U w,cell_upper S U v]
  have h4 : cell S U v < cell S U w + 2 := by exact_mod_cast h2
  have h5 : cell S U w < cell S U v + 2 := by exact_mod_cast h3
  unfold close
  omega

lemma Frame.diameter_close (hf : Frame A X S) (hu : 0 < U)
    (hv : v ∈ A) (hw : w ∈ A) (h : close (cell S U v) (cell S U w)) :
    |(det v w:ℝ)| ≤ 8*U := by
  have hxy : X v * X w ≤ 4 := by nlinarith [hf.radial v hv,hf.radial w hw]
  rw [hf.product v hv w hw]
  exact le_trans (mul_le_mul hxy (cell_spacing h hu) (abs_nonneg _) (by norm_num))
    (le_of_eq (by ring))

lemma Frame.box_shape (hf : Frame A X S) (ha : Shape N A) (hu : 0 < U) (i : ℤ) :
    Shape (8*U) (boxAt A (cell S U) i) := by
  have h := ha.subset (boxAt_subset A (cell S U) i)
  refine ⟨h.primitive,h.separate,?_⟩
  intro v hv w hw
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  exact hf.diameter_close hu hv hw (by rw [hv',hw']; unfold close; omega)

lemma Frame.cells_at_top (hf : Frame A X S) (ha : Shape N A) (hu : 0 < U) (hn : N ≤ U)
    (hv : v ∈ A) (hw : w ∈ A) : close (cell S U v) (cell S U w) := by
  apply cell_close_of_spacing hu
  have h := ha.diameter v hv w hw
  rw [hf.product v hv w hw] at h
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (hf.radial v hv).1 (hf.radial w hw).1)) (h.trans hn)

lemma boxAt_inc (hv : v ∈ boxAt A (cell S U) i) : 0 ≤ S v/U - i ∧ S v/U - i ≤ 1 := by
  obtain ⟨_,rfl⟩ := mem_filter.mp hv
  constructor <;> linarith [cell_lower S U v,cell_upper S U v]

lemma boxAt_shift (hw : w ∈ boxAt A (cell S U) j) (hij : i+2 ≤ j ∧ j ≤ i+3) :
    2 ≤ S w/U - i ∧ S w/U - i ≤ 4 := by
  have h := boxAt_inc hw
  have h1 : (i:ℝ)+2 ≤ j := by exact_mod_cast hij.1
  have h2 : (j:ℝ) ≤ i+3 := by exact_mod_cast hij.2
  constructor <;> linarith

lemma Frame.cross_box (hf : Frame A X S) (hu : 0 < U) (hij : i+2 ≤ j ∧ j ≤ i+3)
    (hv : v ∈ boxAt A (cell S U) i) (hw : w ∈ boxAt A (cell S U) j) :
    |(det v w:ℝ)| = U * (X v * X w * ((S w/U - i) - (S v/U - i))) := by
  have h1 := boxAt_inc hv
  have h2 := boxAt_shift hw hij
  have h3 : 0 ≤ S w/U-S v/U := by linarith
  rw [← sub_div] at h3
  have hn : 0 ≤ S w-S v := by simpa using (le_div_iff₀ hu).mp h3
  rw [hf.product v (mem_filter.mp hv).1 w (mem_filter.mp hw).1,abs_of_nonneg hn]
  field_simp
  ring

end

end WangSieve

end SourceProjCells

/- ProjNear -/
section SourceProjNear

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def atGrid (G : Multiplier) (c : ZPoint → ℤ) (p : ℤ → ℤ → Prop) : Multiplier :=
  fun q v w => if p (c v) (c w) then G q v w else 0

variable {I : Finset ℕ} {A B : Finset ZPoint} {C : ℝ}

lemma mixed_congr {a b : Label} {F G : Multiplier}
    (h : ∀ v ∈ A, ∀ w ∈ B, ∀ q ∈ I, F q v w = G q v w) :
    mixed I A B a b F = mixed I A B a b G := by
  exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => sum_congr rfl fun q hq =>
    by rw [h v hv w hw q hq]

lemma mixed_add (I : Finset ℕ) (A B : Finset ZPoint) (a b : Label) (F G : Multiplier) :
    mixed I A B a b (fun q v w => F q v w + G q v w) =
      mixed I A B a b F + mixed I A B a b G := by
  simp only [mixed,mul_add,sum_add_distrib]

lemma grid_terms (I : Finset ℕ) (A : Finset ZPoint) (a : Label) (G : Multiplier)
    (c : ZPoint → ℤ) (p : ℤ → ℤ → Prop) :
    mixed I A A a a (atGrid G c p) =
      ∑ i ∈ A.image c, ∑ j ∈ A.image c,
        if p i j then mixed I (boxAt A c i) (boxAt A c j) a a G else 0 := by
  let J := A.image c
  have hJ : ∀ v ∈ A, c v ∈ J := fun _ hv => mem_image_of_mem _ hv
  unfold mixed
  rw [← sum_fiberwise_of_maps_to hJ]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext v
    rw [← sum_fiberwise_of_maps_to hJ]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hp : p i j
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => sum_congr rfl fun q _ => ?_
    simp only [atGrid,(mem_filter.mp hv).2,(mem_filter.mp hw).2,hp,ite_true]
  · rw [ite_eq_right hp]
    refine sum_eq_zero fun v hv => sum_eq_zero fun w hw => sum_eq_zero fun q _ => ?_
    simp only [atGrid,(mem_filter.mp hv).2,(mem_filter.mp hw).2,hp,ite_false,mul_zero]

lemma wt_fibers (A : Finset ZPoint) (c : ZPoint → ℤ) (a : Label) :
    (∑ i ∈ A.image c, wt (boxAt A c i) a) = wt A a :=
  sum_fiberwise_of_maps_to (g := c) (fun _ h => mem_image_of_mem _ h) _

lemma sum_degree (J : Finset ℤ) (p : ℤ → ℤ → Prop) (b : ℤ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i j, p i j → i-3 ≤ j ∧ j ≤ i+3) :
    (∑ i ∈ J, ∑ j ∈ J, if p i j then b i else 0) ≤ 7 * ∑ i ∈ J, b i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : J.filter (p i) ⊆ Icc (i-3) (i+3) :=
    fun j h => mem_Icc.mpr (hc i j (mem_filter.mp h).2)
  have hcard : (J.filter (p i)).card ≤ 7 := by
    have ht := card_le_card hs
    rw [Int.card_Icc] at ht
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hb _)

lemma grid_control (a : Label) (G : Multiplier) (c : ZPoint → ℤ) (p : ℤ → ℤ → Prop)
    (hC : 0 ≤ C) (hc : ∀ i j, p i j → i-3 ≤ j ∧ j ≤ i+3)
    (h : ∀ i j, p i j → Controls I (boxAt A c i) (boxAt A c j) G C) :
    |mixed I A A a a (atGrid G c p)| ≤ 14 * C * wt A a := by
  let b := fun i => wt (boxAt A c i) a
  let J := A.image c
  have hb : ∀ i, 0 ≤ b i := fun _ => wt_nonneg _ _
  have h1 := sum_degree J p b hb hc
  have h2 := sum_degree J (fun i j => p j i) b hb
    (fun i j hj => by have := hc j i hj; omega)
  rw [sum_comm] at h2
  have he : (∑ i ∈ J, b i) = wt A a := wt_fibers _ _ _
  rw [he] at h1 h2
  rw [grid_terms]
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, C *
        ((if p i j then b i else 0) + (if p i j then b j else 0)) := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
      by_cases hp : p i j
      · simp only [hp,ite_true]
        exact h i j hp a a
      · simp [hp]
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib]
      exact le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC) (le_of_eq (by ring))

end

end WangSieve

end SourceProjNear

/- ProjWeight -/
section SourceProjWeight

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def hWeight (q : ℕ) : ℝ := (q:ℝ) / psi q

def weightedDiff (R : ℝ) (P t : ℕ) (D : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (P/t), hWeight (t*k) *
    (D / ((t:ℝ)*k)^2 * blockW (D / (R*(t:ℝ)*k)) - blockW (((t:ℝ)*k)/R))

def WeightedProfile : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R U : ℝ) (P t : ℕ), 1 ≤ R → 0 < U → U ≤ 16*R^2 →
      R^2 ≤ P → 16*U ≤ R*P → 1 ≤ t → t ≤ P →
      LittleProfile (C*(P:ℝ)^δ*(R^2/U)) (fun x => weightedDiff R P t (U*x))

def WeightedFlat : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R : ℝ) (P t : ℕ), 1 ≤ R → 1 ≤ t → t ≤ P →
    (|weightedDiff R P t 0| ≤ C*(R/t)) ∧
    ∀ D : ℝ, 0 ≤ D → D ≤ R*t → weightedDiff R P t D = weightedDiff R P t 0

end

end WangSieve

end SourceProjWeight

/- ProjEnds -/
section SourceProjEnds

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def MainWindow (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → 4*N ≤ Q^2 →
    ∀ A : Finset ZPoint, Shape N A → ∀ I : Finset ℕ,
    (∀ q ∈ I, Q ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*Q) →
    DirectBound I A (C * (Q*N)^ε * (Q^2 + N^(2*α-1) * Q^(2-2*α)))

lemma MainWindow.wide {α : ℝ} (h : MainWindow α) : WideQ α := by
  intro ε hε
  have hδ : 0 < ε/2 := by positivity
  obtain ⟨C,hC,H⟩ := h (ε/2) hδ
  refine ⟨geomCost (ε/2)*C,mul_pos (geomCost_pos hδ) hC,?_⟩
  intro Q N hq hn hh A ha I hi b
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hq (by norm_num : (1:ℝ)<2)
  have hb := binary_cover_bound ha.primitive hk'
    (I := I) (fun q hq => ⟨(hi q hq).1,(hi q hq).2.1⟩) (H Q N hq hn hh A ha) b
  have hq0 : 0 < Q := by linarith
  have hn0 : 0 < N := by linarith
  have hd := dyad_cost hδ (hk.trans (le_mul_of_one_le_right hq0.le hn))
  refine le_trans hb ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) (le_of_eq ?_)
  rw [show (Q*N)^ε = (Q*N)^(ε/2) * (Q*N)^(ε/2) by
    rw [← Real.rpow_add (by positivity),add_halves]]
  ring

lemma prim.pos_unique {v w : ZPoint} (hv : prim v) (hw : prim w)
    (hp : 0 < v.2) (hq : 0 < w.2) (h : det v w = 0) : v = w := by
  obtain ⟨r,s,hr⟩ := hv
  obtain ⟨a,b,ha⟩ := hw
  let t := r*w.1+s*w.2
  unfold det at h
  have h1 : t*v.1 = w.1 := by unfold t; linear_combination w.1 * hr + s * h
  have h2 : t*v.2 = w.2 := by unfold t; linear_combination w.2 * hr - r * h
  have hu : IsUnit t := IsUnit.of_mul_eq_one (a*v.1+b*v.2) (by
    rw [← h1,← h2] at ha
    linear_combination ha)
  rcases Int.isUnit_eq_one_or hu with he | he
  · rw [he,one_mul] at h1 h2
    exact Prod.ext h1 h2
  rw [he,neg_one_mul] at h2
  omega

lemma shape_rectangle {M L : ℕ} {A : Finset ZPoint}
    (ha : ∀ v ∈ A, prim v ∧ v.1.natAbs ≤ M ∧ 0 < v.2 ∧ v.2.natAbs ≤ L) :
    Shape (2*(M:ℝ)*L) A := by
  refine ⟨fun v hv => (ha v hv).1,?_,?_⟩
  · intro v hv w hw
    exact (ha v hv).1.pos_unique (ha w hw).1 (ha v hv).2.2.1 (ha w hw).2.2.1
  · intro v hv w hw
    have hb (u : ZPoint) (hu : u ∈ A) : |(u.1:ℝ)| ≤ M ∧ |(u.2:ℝ)| ≤ L := by
      simpa using And.intro (Nat.cast_le (α := ℝ) |>.mpr (ha u hu).2.1)
        (Nat.cast_le (α := ℝ) |>.mpr (ha u hu).2.2.2)
    unfold det
    push_cast
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul,abs_mul,mul_comm |(v.2:ℝ)|]
    exact le_trans (add_le_add (mul_le_mul (hb v hv).1 (hb w hw).2 (abs_nonneg _) (by positivity))
      (mul_le_mul (hb w hw).1 (hb v hv).2 (abs_nonneg _) (by positivity))) (le_of_eq (by ring))

lemma FirstExp.rect (h : FirstExp 1) : RectSieve := by
  intro ε hε
  obtain ⟨C,hC,H⟩ := h ε hε
  refine ⟨2*C*(2:ℝ)^ε, by positivity, ?_⟩
  intro Q M L hq hm hl A ha b
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hn : (1:ℝ) ≤ 2*M*L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hm') hl'
  have hz := H Q (2*M*L) (by exact_mod_cast hq) hn A (shape_rectangle ha)
    (Icc 1 Q) (fun q h => ⟨(mem_Icc.mp h).1,Nat.cast_le.mpr (mem_Icc.mp h).2,one_dvd _⟩) b
  refine le_trans hz (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Real.rpow_one,show (Q:ℝ)*(2*M*L) = 2*((Q:ℝ)*M*L) by ring,
    Real.mul_rpow (by norm_num) (by positivity)]
  have hh : (Q:ℝ)^2+2*M*L ≤ 2*((Q:ℝ)^2+M*L) := by nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) (le_of_eq (by ring))

theorem FirstExp.rational (h : FirstExp 1) : RationalSieve := rationalSieve_of_rect h.rect

end

end WangSieve

end SourceProjEnds

/- ProjSwitchDef -/
section SourceProjSwitchDef

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def byDist (F : ℕ → ℝ → ℝ) : Multiplier :=
  fun q v w => F q |(det v w:ℝ)|

def SwitchedEstimate (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (R N : ℝ) (P : ℕ), 1 ≤ R → 1 ≤ N → N ≤ R^2 →
      16*R^2 ≤ P → (P:ℝ) ≤ 32*R^2 →
    ∀ (A : Finset ZPoint), Shape N A → ∀ a : Label,
    |mixed (Icc 1 ⌊N/R⌋₊) A A a a (byDist (weightedDiff R P))| ≤
      C*(R*N)^ε * (R^2 + N^(2*α-1) * R^(2-2*α)) * wt A a

end

end WangSieve

end SourceProjSwitchDef

/- ProjStrips -/
section SourceProjStrips

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

variable {I : Finset ℕ} {A B : Finset ZPoint} {D C T N U : ℝ}
variable {X S : ZPoint → ℝ} {F : ℕ → ℝ → ℝ}

lemma byDist_swap (F : ℕ → ℝ → ℝ) (q : ℕ) (v w : ZPoint) :
    byDist F q v w = byDist F q w v := by
  simp only [byDist,det_swap v w,Int.cast_neg,abs_neg]

lemma Controls.byDist_swap {H : ℕ → ℝ → ℝ} (h : Controls I A B (byDist H) C) :
    Controls I B A (byDist H) C := by
  have he : (fun q w v => byDist H q v w) = byDist H := by
    funext q w v
    exact WangSieve.byDist_swap H q v w
  exact he ▸ h.swap

lemma Frame.make_window (hf : Frame A X S) (ha : Shape N A) (hu : 0 < U)
    (ht : Delta T (8*U) D) (hd : 0 ≤ D) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ T) (i j : ℤ) :
    Window I (boxAt A (cell S U) i) (boxAt A (cell S U) j) D := by
  have hb := hf.box_shape ha hu
  have hm (k : ℤ) : DirectBound I (boxAt A (cell S U) k) D :=
    ht _ (hb k) I (fun q hq => ⟨(hi q hq).1,(hi q hq).2,one_dvd _⟩)
  exact ⟨hd,fun q hq => (hi q hq).1,(hb i).primitive,(hb j).primitive,hm i,hm j⟩

lemma Frame.flat_bound (hf : Frame A X S) (ha : Shape N A) (hu : 0 < U)
    (ht : Delta T (8*U) D) (hd : 0 ≤ D) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ T)
    (hm : 0 ≤ C) (h0 : ∀ q ∈ I, |F q 0| ≤ C)
    (hc : ∀ q ∈ I, ∀ z : ℝ, 0 ≤ z → z ≤ 8*U → F q z = F q 0) (a : Label) :
    |mixed I A A a a (atGrid (byDist F) (cell S U) close)| ≤ 14 * (C*D) * wt A a := by
  refine grid_control a _ _ _ (by positivity) (fun i j h => by unfold close at h; omega) ?_
  intro i j h b c
  have hw := hf.make_window ha hu ht hd hi i j
  have he : mixed I (boxAt A (cell S U) i) (boxAt A (cell S U) j) b c (byDist F) =
      mixed I (boxAt A (cell S U) i) (boxAt A (cell S U) j) b c (fun q _ _ => F q 0) := by
    apply mixed_congr
    intro v hv w hw' q hq
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw',hw''⟩ := mem_filter.mp hw'
    exact hc q hq _ (abs_nonneg _) (hf.diameter_close hu hv hw' (by rw [hv',hw'']; exact h))
  rw [he]
  exact hw.constant b c _ hm h0

lemma Frame.profile_pair (hf : Frame A X S) (ha : Shape N A) (hu : 0 < U)
    (ht : Delta T (8*U) D) (hd : 0 ≤ D) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ T)
    (hm : 0 ≤ C) (hc : ∀ q ∈ I, LittleProfile C (fun z => F q (U*z)))
    {i j : ℤ} (hij : i+2 ≤ j ∧ j ≤ i+3) :
    Controls I (boxAt A (cell S U) i) (boxAt A (cell S U) j) (byDist F) (sepCost 4 C D) := by
  have hw := hf.make_window ha hu ht hd hi i j
  let V := fun w => S w/U - i
  have ht' := hw.separate hm (F := fun q z => F q (U*z)) hc
    (X := X) (Y := X) (U := V) (V := V)
    (fun v hv => hf.radial v (mem_filter.mp hv).1)
    (fun w hw => hf.radial w (mem_filter.mp hw).1)
    (fun _ hv => boxAt_inc hv) (fun _ hw => boxAt_shift hw hij)
  intro a b
  have he : mixed I (boxAt A (cell S U) i) (boxAt A (cell S U) j) a b (byDist F) =
      mixed I (boxAt A (cell S U) i) (boxAt A (cell S U) j) a b
        (fun q v w => F q (U * (X v * X w * (V w - V v)))) := by
    apply mixed_congr
    intro v hv w hw' q _
    rw [byDist,hf.cross_box hu hij hv hw']
  rw [he]
  exact ht' a b

lemma Frame.shell_bound (hf : Frame A X S) (ha : Shape N A) (hu : 0 < U)
    (ht : Delta T (8*U) D) (hd : 0 ≤ D) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ T)
    (hm : 0 ≤ C) (hc : ∀ q ∈ I, LittleProfile C (fun z => F q (U*z))) (a : Label) :
    |mixed I A A a a (atGrid (byDist F) (cell S U) shell)| ≤
      14 * sepCost 4 C D * wt A a := by
  refine grid_control a _ _ _ (sepCost_nonneg _ hm hd) (fun i j h => by
    have := shell_gap h
    omega) ?_
  intro i j h
  rcases shell_gap h with h1|h1
  · exact hf.profile_pair ha hu ht hd hi hm hc h1
  · exact (hf.profile_pair ha hu ht hd hi hm hc h1).byDist_swap

lemma atGrid_double (G : Multiplier) (S : ZPoint → ℝ) (U : ℝ) (q : ℕ) (v w : ZPoint) :
    atGrid G (cell S (2*U)) close q v w =
      atGrid G (cell S U) close q v w + atGrid G (cell S U) shell q v w := by
  simp only [atGrid,cell_double,shell]
  by_cases h : close (cell S U v) (cell S U w)
  · simp [h,close_double h]
  · simp [h]

end

end WangSieve

end SourceProjStrips

/- ProjScale -/
section SourceProjScale

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def switchSize (α R N : ℝ) : ℝ := R^2 + N^(2*α-1) * R^(2-2*α)

def blockBudget (α R G T U : ℝ) : ℝ :=
  14 * sepCost 4 (G*(R^2/U)) (G*((2*T)^(2*α) + 8*U))

def shellFactor : ℝ := 14 * 129^4 * 136

lemma shellFactor_pos : 0 < shellFactor := by unfold shellFactor; positivity

structure ScaleData (α R N : ℝ) (P : ℕ) (G : ℝ) : Prop where
  alpha : 1 ≤ α
  upper : α ≤ 2
  radius : 1 ≤ R
  area : 1 ≤ N
  limit : N ≤ R^2
  period : 16*R^2 ≤ P
  cost : 1 ≤ G
  depth : ∀ k : ℕ, (2:ℝ)^k ≤ 32*(R*N)^2 → (k:ℝ)+1 ≤ G
  localBound : ∀ T U : ℝ, 1 ≤ T → T ≤ N/R → R*T/8 ≤ U → U ≤ N →
    Delta (2*T) (8*U) (G*((2*T)^(2*α) + 8*U))
  flat : ∀ t : ℕ, 1 ≤ t → t ≤ P →
    (|weightedDiff R P t 0| ≤ G*(R/t)) ∧
    ∀ D : ℝ, 0 ≤ D → D ≤ R*t → weightedDiff R P t D = weightedDiff R P t 0
  profile : ∀ (U : ℝ) (t : ℕ), 0 < U → U ≤ N → 1 ≤ t → t ≤ P →
    LittleProfile (G*(R^2/U)) (fun z => weightedDiff R P t (U*z))

variable {α R N G T U : ℝ} {P : ℕ}

lemma ScaleData.rpos (h : ScaleData α R N P G) : 0 < R := zero_lt_one.trans_le h.radius

lemma ScaleData.npos (h : ScaleData α R N P G) : 0 < N := zero_lt_one.trans_le h.area

lemma ScaleData.gpos (h : ScaleData α R N P G) : 0 < G := zero_lt_one.trans_le h.cost

lemma ScaleData.size_eq (h : ScaleData α R N P G) :
    switchSize α R N = R^2 + R*(N/R)^(2*α-1) := by
  rw [switchSize,Real.div_rpow h.npos.le h.rpos.le,div_eq_mul_inv,← Real.rpow_neg h.rpos.le]
  congr 1
  symm
  calc
    _ = N^(2*α-1) * (R^(1:ℝ) * R^(-(2*α-1))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add h.rpos]; ring_nf

lemma ScaleData.size_nonneg (h : ScaleData α R N P G) : 0 ≤ switchSize α R N := by
  have hr := h.rpos
  have hn := h.npos
  unfold switchSize
  positivity

lemma ScaleData.block_cost (h : ScaleData α R N P G) (ht : 1 ≤ T) (ht' : T ≤ N/R)
    (hu : R*T/8 ≤ U) : blockBudget α R G T U ≤ shellFactor * G^2 * switchSize α R N := by
  have hr := h.rpos
  have ht0 := zero_lt_one.trans_le ht
  have hu0 := lt_of_lt_of_le (by positivity : 0 < R*T/8) hu
  have hm : (2*T)^(2*α) ≤ 16 * T^(2*α) := by
    rw [Real.mul_rpow (by norm_num) ht0.le]
    exact mul_le_mul_of_nonneg_right (le_trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by linarith [h.upper] : 2*α ≤ 4)) (by norm_num)) (by positivity)
  have hx : R^2/U ≤ 8*R/T := by
    rw [div_le_div_iff₀ hu0 ht0]
    nlinarith [mul_le_mul_of_nonneg_left hu hr.le]
  have htx : T^(2*α-1) ≤ (N/R)^(2*α-1) :=
    Real.rpow_le_rpow ht0.le ht' (by linarith [h.alpha])
  have hz : R^2/U * (2*T)^(2*α) ≤ 128*R*(N/R)^(2*α-1) := calc
    _ ≤ 8*R/T * (16*T^(2*α)) := mul_le_mul hx hm (by positivity) (by positivity)
    _ = 128*R*T^(2*α-1) := by rw [Real.rpow_sub_one ht0.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htx (by positivity)
  have h8 : R^2/U * (8*U) = 8*R^2 := by field_simp
  have he : R^2/U * ((2*T)^(2*α)+8*U) ≤ 136 * switchSize α R N := by
    rw [h.size_eq,mul_add,h8]
    have hh : 0 ≤ R * (N/R)^(2*α-1) := by have := h.npos; positivity
    linarith [sq_nonneg R]
  unfold blockBudget shellFactor sepCost
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 14 * (129:ℝ)^4 * G^2 by positivity)
  linarith only [hmul]

end

end WangSieve

end SourceProjScale
