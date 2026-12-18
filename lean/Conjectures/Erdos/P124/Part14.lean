import Conjectures.Erdos.P124.Part13
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPTV
open Finset
open scoped Classical
variable {Ω Γ Θ A B C : Type*} [Fintype Ω] [Fintype Γ] [Fintype Θ]
variable {p : epLaw Ω} {q : epLaw Γ} {r : epLaw Θ}

def epLaw.Near (p : epLaw Ω) (q : epLaw Γ) (X : Ω → A) (Y : Γ → A) (ε : ℝ) : Prop :=
  ∀ f : A → ℝ, (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
    |p.E (fun i => f (X i)) - q.E (fun i => f (Y i))| ≤ ε

lemma epLaw.near_refl (p : epLaw Ω) (X : Ω → A) : p.Near p X X 0 := by
  intro f _ _
  simp

lemma epLaw.Near.mono {X : Ω → A} {Y : Γ → A} {ε δ : ℝ}
    (h : p.Near q X Y ε) (hle : ε ≤ δ) : p.Near q X Y δ :=
  fun f hf hg => (h f hf hg).trans hle

lemma epLaw.Near.symm {X : Ω → A} {Y : Γ → A} {ε : ℝ}
    (h : p.Near q X Y ε) : q.Near p Y X ε := by
  intro f hf hg
  rw [abs_sub_comm]
  exact h f hf hg

lemma epLaw.Near.trans {X : Ω → A} {Y : Γ → A} {Z : Θ → A} {ε δ : ℝ}
    (h : p.Near q X Y ε) (g : q.Near r Y Z δ) : p.Near r X Z (ε+δ) := by
  intro f hf hg
  exact (abs_sub_le _ _ _).trans (add_le_add (h f hf hg) (g f hf hg))

lemma epLaw.Near.comp {X : Ω → A} {Y : Γ → A} {ε : ℝ}
    (h : p.Near q X Y ε) (g : A → B) :
    p.Near q (fun i => g (X i)) (fun j => g (Y j)) ε :=
  fun f hf hg => h (f ∘ g) (fun _ => hf _) (fun _ => hg _)

lemma epLaw.E_nn (p : epLaw Ω) (f : Ω → ℝ) (hf : ∀ i, 0 < p.w i → 0 ≤ f i) :
    0 ≤ p.E f := by simpa [E_const] using p.E_mono (f:=fun _ => 0) hf

lemma epLaw.E_le (p : epLaw Ω) (f : Ω → ℝ) {c : ℝ} (hf : ∀ i, 0 < p.w i → f i ≤ c) :
    p.E f ≤ p.mass * c := by simpa [E_const] using p.E_mono (g:=fun _ => c) hf

lemma epLaw.le_E (p : epLaw Ω) (f : Ω → ℝ) {c : ℝ} (hf : ∀ i, 0 < p.w i → c ≤ f i) :
    p.mass * c ≤ p.E f := by simpa [E_const] using p.E_mono (f:=fun _ => c) hf

lemma epLaw.abs_E_le (p : epLaw Ω) (f : Ω → ℝ) {c : ℝ} (hf : ∀ i, 0 < p.w i → |f i| ≤ c) :
    |p.E f| ≤ p.mass * c := by
  rw [abs_le]
  exact ⟨by simpa using p.le_E f (fun i hi => (abs_le.mp (hf i hi)).1),
    p.E_le f (fun i hi => (abs_le.mp (hf i hi)).2)⟩

lemma epLaw.Near.abs_E {X : Ω → A} {Y : Γ → A} {ε M : ℝ}
    (h : p.Near q X Y ε) (f : A → ℝ) (hM : 0 < M)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, f a ≤ M) :
    |p.E (fun i => f (X i)) - q.E (fun i => f (Y i))| ≤ ε*M := by
  have hh := h (fun a => f a * M⁻¹) (fun _ => mul_nonneg (hf _) (inv_nonneg.mpr hM.le))
    (fun a => by simpa [← div_eq_mul_inv] using (div_le_one hM).mpr (hg a))
  rw [p.E_mul,q.E_mul,← sub_mul,abs_mul,abs_of_pos (inv_pos.mpr hM),← div_eq_mul_inv] at hh
  exact (div_le_iff₀ hM).mp hh

lemma epLaw.Near.prod {X : Ω → A} {Y : Γ → A} {ε : ℝ}
    (h : p.Near q X Y ε) (hr : r.mass = 1) (g : A → Θ → B) :
    (p.prod r).Near (q.prod r) (fun i => g (X i.1) i.2) (fun j => g (Y j.1) j.2) ε := by
  intro f hf hg
  rw [epLaw.E_prod,epLaw.E_prod]
  exact h (fun a => r.E (fun k => f (g a k))) (fun _ => r.E_nn _ (fun _ _ => hf _))
    (fun a => by simpa [hr] using r.E_le (fun k => f (g a k)) (fun _ _ => hg _))

lemma epLaw.Near.mix (p : epLaw Ω) {X Y : Ω × Γ → A} {ε : ℝ} (hp : p.mass = 1)
    (h : ∀ i, 0 < p.w i → q.Near q (fun j => X (i,j)) (fun j => Y (i,j)) ε) :
    (p.prod q).Near (p.prod q) X Y ε := by
  intro f hf hg
  rw [epLaw.E_prod,epLaw.E_prod,← epLaw.E_sub]
  exact (p.abs_E_le _ (fun i hi => h i hi f hf hg)).trans_eq (by simp [hp])

lemma epLaw.sum_atom_le (p : epLaw Ω) (X : Ω → A) (s : Finset A) :
    ∑ a ∈ s, p.atom X a ≤ p.mass := by
  simp only [atom_eq_E,E]
  rw [sum_comm]
  unfold mass
  apply sum_le_sum
  intro i _
  by_cases h : X i ∈ s <;> simp [mul_ite,h,p.nn]

lemma epLaw.Hc_le_of_near {X : Ω → A} {Y : Ω → B} {U : Γ → A} {V : Γ → B}
    {ε N : ℝ} (h : p.Near q (epJoint Y X) (epJoint V U) ε)
    (hN : 1 ≤ N) (hs : ∀ y ∈ p.vals Y, (((p.slice Y y).vals X).card : ℝ) ≤ N) :
    p.Hc X Y ≤ q.Hc U V + q.mass * Real.log 2 + ε * (Real.log 2 + Real.log N) := by
  have hN' : 0 < N := by linarith
  let w (y : B) (x : A) := (q.slice V y).atom U x / q.atom V y + N⁻¹
  have hlow (y : B) (x : A) : N⁻¹ ≤ w y x :=
    le_add_of_nonneg_left (div_nonneg ((q.slice V y).atom_nn _ _) (q.atom_nn _ _))
  have hw (y : B) (x : A) : 0 < w y x := (inv_pos.mpr hN').trans_le (hlow y x)
  have hupper (y : B) (x : A) : w y x ≤ 2 := by
    have hu : (q.slice V y).atom U x / q.atom V y ≤ 1 := by
      rcases (q.atom_nn V y).eq_or_lt with he|hy
      · simp [← he]
      · exact (div_le_one hy).mpr ((q.slice V y).atom_le_mass _ _)
    have ht : N⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ hN)
    unfold w
    linarith
  have hsum : ∀ y ∈ p.vals Y, ∑ x ∈ (p.slice Y y).vals X, w y x ≤ 2 := by
    intro y hy
    let s := (p.slice Y y).vals X
    have hu : (∑ x ∈ s, (q.slice V y).atom U x) / q.atom V y ≤ 1 := by
      rcases (q.atom_nn V y).eq_or_lt with he|hy'
      · simp [← he]
      · exact (div_le_one hy').mpr ((q.slice V y).sum_atom_le _ _)
    have ht : (s.card : ℝ) / N ≤ 1 := (div_le_one hN').mpr (hs y hy)
    unfold w
    rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
    exact (add_le_add hu ht).trans (by norm_num)
  let f (z : B × A) := Real.log 2 - Real.log (w z.1 z.2)
  have hf : ∀ z, 0 ≤ f z := fun z =>
    sub_nonneg.mpr (Real.log_le_log (hw _ _) (hupper _ _))
  have hg : ∀ z, f z ≤ Real.log 2 + Real.log N := by
    intro z
    have h' := Real.log_le_log (inv_pos.mpr hN') (hlow z.1 z.2)
    rw [Real.log_inv] at h'
    unfold f
    linarith
  have hm : 0 < Real.log 2 + Real.log N :=
    (add_pos_of_pos_of_nonneg) (Real.log_pos (by norm_num)) (Real.log_nonneg hN)
  have ht := le_of_abs_le (h.abs_E f hm hf hg)
  have hq : q.E (fun i => f (epJoint V U i)) ≤ q.Hc U V + q.mass * Real.log 2 := by
    rw [q.Hc_eq_E, ← q.E_const, ← q.E_add]
    apply E_mono
    intro i hi
    have ha := q.atom_pos (epJoint V U) hi
    have hb := q.atom_pos V hi
    have he : q.atom (epJoint V U) (epJoint V U i) / q.atom V (V i) ≤ w (V i) (U i) := by
      simp only [epJoint_apply,atom_pair,w]
      exact le_add_of_nonneg_right (inv_nonneg.mpr hN'.le)
    have hh := Real.log_le_log (div_pos ha hb) he
    rw [Real.log_div ha.ne' hb.ne'] at hh
    simp only [f,epJoint_apply] at *
    linarith
  have hp : p.Hc X Y ≤ p.E (fun i => f (epJoint Y X i)) :=
    p.Hc_le_cost X Y w (fun _ => 2) (by intros; norm_num) (fun _ _ _ _ => hw _ _) hsum
  linarith

end EPTV

section EPPinsker
open Finset
open scoped Classical
variable {Ω Γ A B C : Type*} [Fintype Ω] [Fintype Γ]
variable (p : epLaw Ω) (q : epLaw Γ)

noncomputable def epLaw.KL (X : Ω → A) (Y : Γ → A) : ℝ :=
  p.E (fun i => Real.log q.mass - Real.log (q.atom Y (X i))) - p.H X

lemma epLaw.KL_nn (X : Ω → A) (Y : Γ → A) (hq : 0 < q.mass)
    (hs : p.vals X ⊆ q.vals Y) : 0 ≤ p.KL q X Y :=
  sub_nonneg.mpr (p.H_le_cost X (q.atom Y) hq
    (fun _ hx => q.atom_pos_of_mem (hs hx)) (q.sum_atom_le _ _))

lemma epLaw.I_eq_sum_KL (X : Ω → A) (Y : Ω → B) :
    p.I Y X = ∑ x ∈ p.vals X, (p.slice X x).KL p Y Y := by
  simp only [I,KL,sum_sub_distrib,sum_slice_E,← Hc_eq_sum]
  rfl

lemma epLaw.vals_slice_subset (X : Ω → A) (Y : Ω → B) (x : A) :
    (p.slice X x).vals Y ⊆ p.vals Y := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (p.slice X x).mem_vals.mp hy
  exact p.mem_vals_of_pos Y ((p.slice_pos X x i).mp hi).2

lemma epLaw.KL_slice_le (X : Ω → A) (Y : Ω → B) {x : A} (hx : x ∈ p.vals X) :
    (p.slice X x).KL p Y Y ≤ p.I X Y := by
  have hp := (p.atom_pos_of_mem hx).trans_le (p.atom_le_mass _ _)
  rw [I_symm,I_eq_sum_KL]
  exact single_le_sum (f:=fun a => (p.slice X a).KL p Y Y)
    (fun a _ => (p.slice X a).KL_nn p Y Y hp (p.vals_slice_subset _ _ _)) hx

lemma ep_log1p_lb {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    t*x - t^2 ≤ Real.log (1+t*x) := by
  have hy : 0 ≤ t*x := mul_nonneg ht hx
  have ha : 0 < 1+t*x := by linarith
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hu
  have hv : (1+t*x)⁻¹ ≤ 1 - t*x + t^2 := by
    rw [inv_le_iff_one_le_mul₀ ha]
    have hb : (t*x)^2 ≤ t^2 := by
      exact pow_le_pow_left₀ hy ((mul_le_mul_of_nonneg_left hx' ht).trans_eq (mul_one t)) _
    nlinarith [mul_nonneg (sq_nonneg t) hy]
  linarith

lemma epLaw.KL_test (X : Ω → A) (Y : Γ → A) (hq : q.mass = 1)
    (hs : p.vals X ⊆ q.vals Y) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, f a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    t * (p.E (fun i => f (X i)) - p.mass * q.E (fun j => f (Y j))) ≤
        p.KL q X Y + p.mass * t^2 := by
  let M := 1 + t * q.E (fun j => f (Y j))
  let w (a : A) := q.atom Y a * (1+t*f a)
  have he : 0 ≤ q.E (fun j => f (Y j)) := q.E_nn _ (fun _ _ => hf _)
  have hm : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht he)
  have hw (a : A) (ha : a ∈ p.vals X) : 0 < w a :=
    mul_pos (q.atom_pos_of_mem (hs ha))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hf _)))
  have hsum : ∑ a ∈ p.vals X, w a ≤ M := by
    refine (sum_le_sum_of_subset_of_nonneg hs (f:=w)
      (fun a ha _ => mul_nonneg (q.atom_nn _ _) (by
        have := mul_nonneg ht (hf a)
        linarith))).trans_eq ?_
    rw [← q.E_eq_sum Y (fun a => 1+t*f a),E_add,mul_E,E_const,hq,one_mul]
  have hlog : Real.log M ≤ t * q.E (fun i => f (Y i)) := by
    refine (Real.log_le_sub_one_of_pos hm).trans ?_
    unfold M
    linarith
  have hu := p.H_le_cost X w hm hw hsum
  have hv : p.E (fun i => Real.log M - Real.log (w (X i))) ≤
      p.E (fun i => (Real.log q.mass - Real.log (q.atom Y (X i))) +
        (t * q.E (fun j => f (Y j)) + t^2) - t*f (X i)) := by
    apply E_mono
    intro i hi
    have hc := q.atom_pos_of_mem (hs (p.mem_vals_of_pos X hi))
    have hd := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hf (X i)))
    unfold w
    rw [Real.log_mul hc.ne' hd.ne', hq, Real.log_one]
    linarith [ep_log1p_lb ht (hf (X i)) (hg (X i))]
  have hh := hu.trans hv
  rw [p.E_sub,p.E_add,p.E_const,p.mul_E] at hh
  unfold KL
  linarith

lemma epLaw.near_of_KL (X : Ω → A) (Y : Γ → A) (hp : 0 < p.mass) (hq : q.mass = 1)
    (hs : p.vals X ⊆ q.vals Y) {t : ℝ} (ht : 0 < t)
    (h : p.KL q X Y ≤ p.mass*t^2) : p.norm.Near q X Y (2*t) := by
  have hub (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, f a ≤ 1) :
      p.norm.E (fun i => f (X i)) - q.E (fun j => f (Y j)) ≤ 2*t := by
    have hv := p.KL_test q X Y hq hs f hf hg ht.le
    rw [p.E_norm,inv_mul_eq_div,sub_le_iff_le_add,div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ ht
    linarith
  intro f hf hg
  rw [abs_le]
  refine ⟨?_,hub f hf hg⟩
  have hl := hub (fun a => 1-f a) (fun _ => sub_nonneg.mpr (hg _))
    (fun _ => sub_le_self _ (hf _))
  rw [p.norm.E_sub,q.E_sub,p.norm.E_const,q.E_const,p.mass_norm hp,hq] at hl
  linarith

lemma epLaw.near_slice (X : Ω → A) (Y : Ω → B) (hp : p.mass = 1)
    {x : A} (hx : x ∈ p.vals X) {t : ℝ} (ht : 0 < t)
    (h : p.I X Y ≤ p.atom X x * t^2) : (p.slice X x).norm.Near p Y Y (2*t) :=
  (p.slice X x).near_of_KL p Y Y (p.atom_pos_of_mem hx) hp (p.vals_slice_subset _ _ _) ht
    ((p.KL_slice_le _ _ hx).trans h)

end EPPinsker

section EPGrid
open Finset
open scoped Classical
variable {Ω A B : Type*} {b n m d : ℕ}

abbrev epV (d : ℕ) := Fin d → ℝ
abbrev epZ (d : ℕ) := Fin d → ℤ

noncomputable def epFloor (x : epV d) : epZ d := fun j => ⌊x j⌋
noncomputable def epCell (b n : ℕ) (x : epV d) : epZ d := epFloor ((b:ℝ)^n • x)
noncomputable def epCorner (b n : ℕ) (z : epZ d) : epV d := fun j => (z j : ℝ) / (b:ℝ)^n
noncomputable def epSnap (b n : ℕ) (x : epV d) : epV d := epCorner b n (epCell b n x)
def epCoarse (q : ℕ) (z : epZ d) : epZ d := fun j => z j / q

lemma epCell_apply (b n : ℕ) (x : epV d) (j : Fin d) :
    epCell b n x j = ⌊(b:ℝ)^n * x j⌋ := rfl

lemma epCell_coarse (hb : 0 < b) (n k : ℕ) (x : epV d) :
    epCoarse (b^k) (epCell b (n+k) x) = epCell b n x := by
  ext j
  change ⌊(b:ℝ)^(n+k)*x j⌋ / (↑(b^k) : ℤ) = ⌊(b:ℝ)^n * x j⌋
  rw [← Int.floor_div_natCast, Nat.cast_pow, pow_add]
  congr 1
  field_simp

lemma epCell_refines (hb : 0 < b) (hn : m ≤ n) {x y : epV d}
    (h : epCell b n x = epCell b n y) : epCell b m x = epCell b m y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← epCell_coarse hb m k, h, epCell_coarse hb]

lemma epFloor_close {x y : epV d} (h : epFloor x = epFloor y) : ‖x-y‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  have he : ⌊x j⌋ = ⌊y j⌋ := congrFun h j
  constructor
  · have := Int.floor_le (x j)
    rw [he] at this
    linarith [Int.lt_floor_add_one (y j)]
  · have := Int.floor_le (y j)
    rw [← he] at this
    linarith [Int.lt_floor_add_one (x j)]

lemma epCell_close {x y : epV d} (h : epCell b n x = epCell b n y) :
    (b:ℝ)^n * ‖x-y‖ < 1 := by
  unfold epCell at h
  have he := epFloor_close h
  rwa [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (b:ℝ)^n)] at he

lemma epCell_corner (hb : 0 < b) (n : ℕ) (z : epZ d) :
    epCell b n (epCorner b n z) = z := by
  ext j
  rw [epCell_apply]
  unfold epCorner
  rw [mul_div_cancel₀ _ (by positivity : (b:ℝ)^n ≠ 0), Int.floor_intCast]

lemma epCell_snap (hb : 0 < b) (n : ℕ) (x : epV d) :
    epCell b n (epSnap b n x) = epCell b n x := epCell_corner hb n _

lemma epSnap_close (hb : 0 < b) (n : ℕ) (x : epV d) :
    (b:ℝ)^n * ‖x-epSnap b n x‖ < 1 :=
  epCell_close (epCell_snap hb n x).symm

lemma epSnap_upper (hb : 0 < b) (hn : m ≤ n) (x : epV d) :
    (b:ℝ)^m * ‖x-epSnap b n x‖ ≤ 1 := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb' hn) (norm_nonneg _)).trans
    (epSnap_close hb n x).le

lemma epCell_proximity (hb : 0 < b) (hn : m ≤ n) {x y : epV d}
    (h : epCell b n x = epCell b n y) :
    (b:ℝ)^m * ‖x-y‖ < 1 := epCell_close (epCell_refines hb hn h)

lemma epCell_bounds {x y : epV d} {K : ℕ}
    (h : (b:ℝ)^n * ‖x-y‖ ≤ K) (j : Fin d) :
    epCell b n x j ∈ Icc (epCell b n y j - (K:ℤ)) (epCell b n y j + K) := by
  have he := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) j)
    (by positivity : 0 ≤ (b:ℝ)^n)).trans h
  rw [Pi.sub_apply,Real.norm_eq_abs,← abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^n),
    ← abs_mul,abs_le,mul_sub] at he
  rw [mem_Icc,epCell_apply,epCell_apply]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le ((b:ℝ)^n*y j)]
  · rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one ((b:ℝ)^n*y j)]

noncomputable def epBox (K : ℕ) (z : epZ d) : Finset (epZ d) :=
  Fintype.piFinset (fun j => Icc (z j - (K:ℤ)) (z j + K))

lemma epBox_card (K : ℕ) (z : epZ d) : (epBox K z).card = (2*K+1)^d := by
  have h (j : Fin d) : (Icc (z j - (K:ℤ)) (z j + K)).card = 2*K+1 := by
    rw [Int.card_Icc]
    omega
  simp [epBox,Fintype.card_piFinset,h]

lemma epCell_mem_box {x y : epV d} {K : ℕ} (h : (b:ℝ)^n * ‖x-y‖ ≤ K) :
    epCell b n x ∈ epBox K (epCell b n y) :=
  Fintype.mem_piFinset.mpr (epCell_bounds h)

variable [Fintype Ω] (p : epLaw Ω)

omit [Fintype Ω] in
lemma epLaw.ref_cell (X : Ω → epV d) (hb : 0 < b) (hn : m ≤ n) :
    p.Ref (epCell b n ∘ X) (epCell b m ∘ X) :=
  fun _ _ _ _ h => epCell_refines hb hn h

lemma epLaw.cell_card (X : Ω → epV d) (Y : Ω → B)
    {K : ℕ} (h : ∀ i j, 0 < p.w i → 0 < p.w j → Y i = Y j →
      (b:ℝ)^n * ‖X i-X j‖ ≤ K)
    (y : B) (hy : y ∈ p.vals Y) :
    ((p.slice Y y).vals (epCell b n ∘ X)).card ≤ (2*K+1)^d := by
  obtain ⟨j,hj,rfl⟩ := p.mem_vals.mp hy
  rw [← epBox_card K (epCell b n (X j))]
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (p.slice Y _).mem_vals.mp hz
  rw [slice_pos] at hi
  exact epCell_mem_box (h i j hi.2 hj hi.1)

lemma epLaw.Hc_cell_le (X : Ω → epV d) (Y : Ω → B)
    {K : ℕ} (h : ∀ i j, 0 < p.w i → 0 < p.w j → Y i = Y j →
      (b:ℝ)^n * ‖X i-X j‖ ≤ K) :
    p.Hc (epCell b n ∘ X) Y ≤ p.mass * (d * Real.log (2*K+1:ℝ)) := by
  rw [← Real.log_pow]
  apply Hc_le_card _ _ _ (by positivity)
  intro y hy
  exact_mod_cast p.cell_card X Y h y hy

lemma epLaw.H_le_add_Hc (X : Ω → A) (Y : Ω → B) :
    p.H X ≤ p.H Y + p.Hc X Y := by
  rw [← H_chain]
  exact p.H_le_of_ref (p.ref_snd _ _)

variable {C : Type*}

lemma epLaw.Hc_le_add_Hc (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc X Z ≤ p.Hc Y Z + p.Hc X Y := by
  have h : p.Hc X Z ≤ p.Hc (epJoint Y X) Z :=
    p.Hc_le_of_ref ((p.ref_snd Z (epJoint Y X)).trans (p.ref_snd Y X))
  rw [p.Hc_chain Y X Z] at h
  exact h.trans (add_le_add le_rfl (p.Hc_antitone X (p.ref_snd Z Y)))

lemma epLaw.Hc_le_change (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc X Y ≤ p.Hc X Z + p.Hc Z Y := by
  exact (p.Hc_le_add_Hc X Z Y).trans_eq (add_comm (p.Hc Z Y) (p.Hc X Z))

lemma epLaw.cell_children (X : Ω → epV d) (b m k : ℕ) (hb : 0 < b)
    (y : epZ d) (hy : y ∈ p.vals (epCell b m ∘ X)) :
    (((p.slice (epCell b m ∘ X) y).vals (epCell b (m+k) ∘ X)).card : ℝ) ≤
      (3*(b:ℝ)^k)^d := by
  have hg : ∀ i j, 0 < p.w i → 0 < p.w j → (epCell b m ∘ X) i = (epCell b m ∘ X) j →
      (b:ℝ)^(m+k) * ‖X i-X j‖ ≤ ((b^k:ℕ):ℝ) := by
    intro i j _ _ e
    rw [Nat.cast_pow,pow_add,mul_comm ((b:ℝ)^m),mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (epCell_close e).le
  have ha := p.cell_card X _ hg y hy
  have hb' : 1 ≤ b^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc : (2*(b^k)+1)^d ≤ (3*(b^k))^d := Nat.pow_le_pow_left (by omega) _
  exact_mod_cast ha.trans hc

lemma epLaw.Hc_children (X : Ω → epV d) (b m k : ℕ) (hb : 0 < b) :
    p.Hc (epCell b (m+k) ∘ X) (epCell b m ∘ X) ≤
      p.mass * (d * (Real.log 3 + k * Real.log b)) := by
  have h := p.Hc_le_card _ _ (by positivity : 0 < (3*(b:ℝ)^k)^d)
    (p.cell_children X b m k hb)
  rwa [Real.log_pow,Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity),
    Real.log_pow] at h

end EPGrid

section EPSmooth
open Finset
open scoped Classical
variable {Ω Γ : Type*} {b n m d L : ℕ}

noncomputable def epSmShift (d b n : ℕ) {L : ℕ} (u : Fin L) : epV d :=
  fun _ => (u.val:ℝ) / L / (b:ℝ)^n

noncomputable def epSm (b n : ℕ) (x : epV d) {L : ℕ} (u : Fin L) : epZ d :=
  epCell b n (x + epSmShift d b n u)

lemma epSm_apply (hb : 0 < b) (n : ℕ) (x : epV d) (u : Fin L) (j : Fin d) :
    epSm b n x u j = ⌊(b:ℝ)^n * x j + (u.val:ℝ) / L⌋ := by
  simp only [epSm, epCell_apply, Pi.add_apply, epSmShift,mul_add]
  rw [mul_div_cancel₀ _ (by positivity : (b:ℝ)^n ≠ 0)]

lemma epSmShift_bound (hb : 0 < b) (n d : ℕ) (u : Fin L) :
    (b:ℝ)^n * ‖epSmShift d b n u‖ ≤ 1 := by
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (b:ℝ)^n)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hh : (u.val:ℝ) < L := by exact_mod_cast u.isLt
  have hl : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) hh
  rw [Real.norm_eq_abs,epSmShift,abs_of_nonneg (by positivity)]
  gcongr
  exact (div_le_one hl).mpr hh.le

lemma epSm_diff_le (x y : ℝ) (L : ℕ) :
    ∑ i : Fin L, |(⌊x + (i.val:ℝ) / L⌋ : ℝ) - (⌊y + (i.val:ℝ) / L⌋ : ℝ)| ≤
      L * |x-y| + 1 := by
  have hsum (z : ℝ) : ∑ i : Fin L, (⌊z + (i.val:ℝ) / L⌋ : ℝ) = (⌊L * z⌋ : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (⌊z + (j:ℝ) / L⌋ : ℝ))]
    exact_mod_cast Int.sum_floor_add_div z L
  have hu (z w : ℝ) (h : w ≤ z) :
      ∑ i : Fin L, |(⌊z + (i.val:ℝ) / L⌋ : ℝ) - (⌊w + (i.val:ℝ) / L⌋ : ℝ)| ≤
        L * |z-w| + 1 := by
    have hg (i : Fin L) : 0 ≤ (⌊z + (i.val:ℝ) / L⌋ : ℝ) - (⌊w + (i.val:ℝ) / L⌋ : ℝ) :=
      sub_nonneg.mpr (Int.cast_le.mpr (Int.floor_mono (add_le_add_left h _)))
    simp only [abs_of_nonneg (hg _),sum_sub_distrib,hsum,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Int.floor_le ((L:ℝ)*z),Int.lt_floor_add_one ((L:ℝ)*w)]
  rcases le_total y x with h|h
  · exact hu x y h
  · simpa only [abs_sub_comm] using hu y x h

lemma epSm_test_lipschitz (f : epZ d → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, f a ≤ 1)
    (x y : epZ d) : |f x - f y| ≤ ∑ j, |(x j:ℝ) - y j| := by
  by_cases h : x = y
  · simp [h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hsep : (1:ℝ) ≤ |(x j:ℝ) - y j| := by
    have hv : (0:ℤ) < |x j - y j| := abs_pos.mpr (sub_ne_zero.mpr hj)
    exact_mod_cast (show (1:ℤ) ≤ |x j - y j| by omega)
  have hv : |f x - f y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hf x,hf y,hg x,hg y]
  exact hv.trans (hsep.trans (single_le_sum (f:=fun i => |(x i:ℝ)-y i|) (fun _ _ => abs_nonneg _) (mem_univ j)))

lemma epSm_near (hb : 0 < b) (hL : 0 < L) (n : ℕ) {x y : epV d} {ε : ℝ}
    (hxy : (b:ℝ)^n * ‖x-y‖ ≤ ε) :
    (epUniform (Fin L)).Near (epUniform (Fin L)) (epSm b n x) (epSm b n y)
      (d * (ε + (L:ℝ)⁻¹)) := by
  intro f hf hg
  rw [epLaw.E_uniform,epLaw.E_uniform,Fintype.card_fin,← mul_sub,← sum_sub_distrib,
    abs_mul,abs_of_pos (by positivity : 0 < (L:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun i _ => epSm_test_lipschitz f hf hg (epSm b n x i) (epSm b n y i)))
    (by positivity)).trans ?_
  rw [sum_comm]
  have hu (j : Fin d) : ∑ i : Fin L, |(epSm b n x i j:ℝ) - epSm b n y i j| ≤ L*ε+1 := by
    simp only [epSm_apply hb]
    apply (epSm_diff_le _ _ _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^n)]
    have hh := norm_le_pi_norm (x-y) j
    rw [Pi.sub_apply,Real.norm_eq_abs] at hh
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (b:ℝ)^n)).trans hxy)
      (by positivity)) le_rfl
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hu j)) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

variable [Fintype Ω] [Fintype Γ] {p : epLaw Ω} {q : epLaw Γ}

noncomputable def epSmVar (b n : ℕ) (X : Ω → epV d) (L : ℕ) : Ω × Fin L → epZ d :=
  fun i => epSm b n (X i.1) i.2

lemma epLaw.near_sm (hb : 0 < b) (hL : 0 < L) (hp : p.mass = 1)
    {X Y : Ω → epV d} {ε : ℝ}
    (hxy : ∀ i, 0 < p.w i → (b:ℝ)^n * ‖X i-Y i‖ ≤ ε) :
    (p.prod (epUniform (Fin L))).Near (p.prod (epUniform (Fin L)))
      (epSmVar b n X L) (epSmVar b n Y L) (d * (ε + (L:ℝ)⁻¹)) := by
  refine epLaw.Near.mix p (q:=epUniform (Fin L)) (X:=epSmVar b n X L) (Y:=epSmVar b n Y L) hp ?_
  intro i hi
  exact epSm_near (x:=X i) (y:=Y i) hb hL n (hxy i hi)

lemma epLaw.Near.sm {X : Ω → epV d} {Y : Γ → epV d} {ε : ℝ}
    (h : p.Near q X Y ε) (b n : ℕ) (hL : 0 < L) :
    (p.prod (epUniform (Fin L))).Near (q.prod (epUniform (Fin L)))
      (epSmVar b n X L) (epSmVar b n Y L) ε := by
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  exact h.prod (epLaw.mass_uniform (Fin L)) (fun x u => epSm b n x u)

end EPSmooth

section EPStep
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {p : epLaw Ω} {b n d L : ℕ}

noncomputable def epSmLaw (p : epLaw Ω) (L : ℕ) := p.prod (epUniform (Fin L))
noncomputable def epShiftVar (b n L : ℕ) (X : Ω → epV d) (v : epV d) :=
  epSmVar b n (fun i => X i + v) L

lemma epLaw.near_prior (hp : p.mass = 1) (hb : 0 < b) (hL : 0 < L)
    (X Y : Ω → epV d) (Z : Ω → A) (v : epV d) {x : A} (hx : x ∈ p.vals Z)
    {t ε : ℝ} (ht : 0 < t)
    (hX : p.I Z X ≤ p.atom Z x * t^2) (hY : p.I Z Y ≤ p.atom Z x * t^2)
    (hxy : ∀ i, 0 < p.w i → Z i = x → (b:ℝ)^n * ‖X i-(Y i+v)‖ ≤ ε)
    (c : epV d) :
    (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L X c)
      (epShiftVar b n L Y (v+c)) (2*t + d*(ε+(L:ℝ)⁻¹) + 2*t) := by
  let q := p.slice Z x
  have hq : 0 < q.mass := p.atom_pos_of_mem hx
  have ha := ((p.near_slice Z X hp hx ht hX).symm.comp (fun z => z+c)).sm b n hL
  have hb' := ((p.near_slice Z Y hp hx ht hY).comp (fun z => z+(v+c))).sm b n hL
  have hc : ∀ i, 0 < q.norm.w i → (b:ℝ)^n * ‖(X i+c) - (Y i + (v+c))‖ ≤ ε := by
    intro i hi
    have hu := (p.slice_pos _ _ _).mp ((q.norm_pos hq _).mp hi)
    rw [← add_assoc,add_sub_add_right_eq_sub]
    exact hxy i hu.2 hu.1
  have hm := epLaw.near_sm (X:=fun i => X i+c) (Y:=fun i => Y i + (v+c))
    (p:=q.norm) hb hL (q.mass_norm hq) hc
  exact (ha.trans hm).trans hb'

lemma epLaw.near_step (hp : p.mass = 1) (hb : 0 < b) (hL : 0 < L)
    (X Y : Ω → epV d) (Z : Ω → A) (v w : epV d) {x y : A}
    (hx : x ∈ p.vals Z) (hy : y ∈ p.vals Z)
    {t ε : ℝ} (ht : 0 < t)
    (hX : p.I Z X ≤ p.atom Z x * t^2) (hY : p.I Z Y ≤ p.atom Z x * t^2)
    (gX : p.I Z X ≤ p.atom Z y * t^2) (gY : p.I Z Y ≤ p.atom Z y * t^2)
    (hxy : ∀ i, 0 < p.w i → Z i = x → (b:ℝ)^n * ‖X i-(Y i+v)‖ ≤ ε)
    (gxy : ∀ i, 0 < p.w i → Z i = y → (b:ℝ)^n * ‖X i-(Y i+w)‖ ≤ ε)
    (c : epV d) :
    (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L Y c)
      (epShiftVar b n L Y (c+(w-v))) (8*t + 2*d*(ε+(L:ℝ)⁻¹)) := by
  have ha := epLaw.near_prior hp hb hL X Y Z v hx ht hX hY hxy (c-v)
  have he := epLaw.near_prior hp hb hL X Y Z w hy ht gX gY gxy (c-v)
  rw [show v+(c-v) = c by abel] at ha
  rw [show w+(c-v) = c+(w-v) by abel] at he
  exact (ha.symm.trans he).mono (by linarith)

lemma epLaw.near_iter (Y : Ω → epV d) (h : epV d) {ε : ℝ}
    (ht : ∀ c, (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L Y c)
      (epShiftVar b n L Y (c+h)) ε) (m : ℕ) :
    (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L Y 0)
      (epShiftVar b n L Y (m • h)) (m*ε) := by
  induction m with
  | zero =>
    rw [zero_smul,Nat.cast_zero,zero_mul]
    exact epLaw.near_refl _ _
  | succ m ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.trans (ht _)

lemma epLaw.near_iter_avg (Y : Ω → epV d) (h : epV d) {ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ c, (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L Y c)
      (epShiftVar b n L Y (c+h)) ε) {M : ℕ} (hM : 0 < M) :
    ((epSmLaw p L).prod (epUniform (Fin M))).Near (epSmLaw p L)
      (fun i => epShiftVar b n L Y (i.2.val • h) i.1)
      (epShiftVar b n L Y 0) (M*ε) := by
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  intro f hf hg
  rw [epLaw.E_prod']
  have hh (m : Fin M) := ((epLaw.near_iter Y h ht m.val).symm.mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast m.isLt.le : (m.val:ℝ) ≤ M) he)) f hf hg
  let F (m : Fin M) := (epSmLaw p L).E (fun i => f (epShiftVar b n L Y (m.val • h) i))
  let C := (epSmLaw p L).E (fun i => f (epShiftVar b n L Y 0 i))
  have hs := (epUniform (Fin M)).abs_E_le (fun m => F m - C) (fun m _ => hh m)
  rw [epLaw.E_sub,epLaw.E_const,epLaw.mass_uniform,one_mul,one_mul] at hs
  exact hs

end EPStep

section EPGridEntropy
open Finset
open scoped Classical
variable {Ω A B C D : Type*} [Fintype Ω] {b n d L : ℕ}

lemma epLaw.atom_id (p : epLaw Ω) (i : Ω) : p.atom id i = p.w i := by
  simp [slice_w,atom,mass]

lemma epLaw.H_uniform_id (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (epUniform Ω).H id = Real.log (Fintype.card Ω) := by
  rw [H,epLaw.mass_uniform]
  simp only [atom_id,id_eq]
  have hw (i : Ω) : (epUniform Ω).w i = (Fintype.card Ω : ℝ)⁻¹ := rfl
  simp only [hw,Real.log_inv,Real.log_one,zero_sub,neg_neg,E_const,mass_uniform,one_mul]

lemma epLaw.H_uniform_inj [Nonempty Ω] (X : Ω → A)
    (h : Function.Injective X) : (epUniform Ω).H X = Real.log (Fintype.card Ω) := by
  rw [← epLaw.H_uniform_id Ω]
  exact (epUniform Ω).H_eq_of_ref (fun _ _ _ _ e => h e) (fun _ _ _ _ e => congrArg X e)

lemma epLaw.Hc_split (p : epLaw Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc Y Z + p.Hc X (epJoint Z Y) ≤ p.Hc X Z + p.Hc Y X := by
  rw [← p.Hc_chain, p.Hc_joint_swap, p.Hc_chain]
  exact add_le_add le_rfl (p.Hc_antitone _ (p.ref_snd _ _))

lemma epLaw.Hc_compare (p : epLaw Ω) (X : Ω → A) (Y : Ω → B) (U : Ω → C) (V : Ω → D) :
    p.Hc X Y ≤ p.Hc U V + p.Hc X U + p.Hc V Y := by
  have ha := p.Hc_le_change X Y V
  have hb := p.Hc_le_add_Hc X U V
  exact ha.trans (add_le_add hb le_rfl)

lemma epLaw.Hc_cell_of_close (p : epLaw Ω) (X Y : Ω → epV d)
    {K : ℕ} (h : ∀ i, 0 < p.w i → (b:ℝ)^n * ‖X i-Y i‖ ≤ K) :
    p.Hc (epCell b n ∘ X) (epCell b n ∘ Y) ≤
      p.mass * (d * Real.log (2*(2*K+1)+1:ℝ)) := by
  have he (i j : Ω) (hi : 0 < p.w i) (hj : 0 < p.w j)
      (e : epCell b n (Y i) = epCell b n (Y j)) :
      (b:ℝ)^n * ‖X i-X j‖ ≤ ((2*K+1:ℕ):ℝ) := by
    have hu : ‖X i - X j‖ ≤ ‖X i-Y i‖ + ‖Y i-Y j‖ + ‖X j-Y j‖ := by
      rw [norm_sub_rev (X j) (Y j)]
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact (dist_triangle _ (Y j) _).trans (add_le_add (dist_triangle _ (Y i) _) le_rfl)
    have hv := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (b:ℝ)^n)
    push_cast
    linarith [epCell_close e, h i hi, h j hj]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    p.Hc_cell_le X (epCell b n ∘ Y) he

lemma epLaw.Hc_adjacent (p : epLaw Ω) (hp : p.mass = 1) (X Y : Ω → epV d)
    (hb : 0 < b) (a k : ℕ) {K : ℕ}
    (h : ∀ i, 0 < p.w i → (b:ℝ)^(a+k) * ‖X i-Y i‖ ≤ K) :
    p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ X) ≤
      p.Hc (epCell b (a+k) ∘ Y) (epCell b a ∘ Y) +
      2*d * Real.log (2*(2*K+1)+1:ℝ) := by
  have hg (i : Ω) (hi : 0 < p.w i) : (b:ℝ)^a * ‖Y i-X i‖ ≤ K := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast hb : (1:ℝ) ≤ b) (Nat.le_add_right a k))
      (norm_nonneg _)).trans (h i hi)
  have he := p.Hc_compare (epCell b (a+k) ∘ X) (epCell b a ∘ X)
    (epCell b (a+k) ∘ Y) (epCell b a ∘ Y)
  have hr := p.Hc_cell_of_close X Y h
  have hs := p.Hc_cell_of_close Y X hg
  rw [hp] at hr hs
  linarith

lemma epLaw.Hc_near_cells {Γ : Type*} [Fintype Γ] (p : epLaw Ω) (q : epLaw Γ)
    (hq : q.mass = 1) (hb : 0 < b)
    (X : Ω → epV d) (Y : Γ → epV d) (a k : ℕ) {ε : ℝ}
    (h : p.Near q (epCell b (a+k) ∘ X) (epCell b (a+k) ∘ Y) ε) :
    p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ X) ≤
      q.Hc (epCell b (a+k) ∘ Y) (epCell b a ∘ Y) + Real.log 2 +
      ε * (Real.log 2 + d * (Real.log 3 + k * Real.log b)) := by
  have he : p.Near q (epJoint (epCell b a ∘ X) (epCell b (a+k) ∘ X))
      (epJoint (epCell b a ∘ Y) (epCell b (a+k) ∘ Y)) ε := by
    unfold epJoint
    simpa only [Function.comp_def,epCell_coarse hb] using
      h.comp (fun z => (epCoarse (b^k) z,z))
  have hg : (1:ℝ) ≤ (3*(b:ℝ)^k)^d := by
    apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by exact_mod_cast hb))
  have ht := epLaw.Hc_le_of_near he hg (p.cell_children X b a k hb)
  rwa [hq,one_mul,Real.log_pow,Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity),
    Real.log_pow] at ht

lemma ep_vmul_norm (m : ℕ) (h : epV d) : ‖m • h‖ = m * ‖h‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ))]

lemma ep_grid_shift_inj (x h : epV d) (hh : 1 ≤ (b:ℝ)^n * ‖h‖) (M : ℕ) :
    Function.Injective (fun i : Fin M => epCell b n (x + i.val • h)) := by
  intro i j he
  by_contra hn
  have hl := epCell_close he
  rw [add_sub_add_left_eq_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ j.val,← sub_smul,norm_smul,Real.norm_eq_abs] at hl
  have hm : (1:ℝ) ≤ |(i.val:ℝ) - j.val| := by
    have hne : (i.val:ℤ) ≠ j.val := by omega
    have hz : (0:ℤ) < |(i.val:ℤ) - j.val| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact_mod_cast (show (1:ℤ) ≤ |(i.val:ℤ)-j.val| by omega)
  nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (b:ℝ)^n * ‖h‖)]

end EPGridEntropy

section EPGridLine
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] {b n d e L : ℕ}

lemma epLaw.Hc_grid_line_lower (p : epLaw Ω) (hp : p.mass = 1)
    (hb : 0 < b) (a k : ℕ) (X : Ω → epV e) (Y Z : Ω → epV d) (h : epV d)
    (hh : 1 ≤ (b:ℝ)^(a+k) * ‖h‖) (hh' : (b:ℝ)^(a+k) * ‖h‖ ≤ 2)
    (hZ : ∀ i, (b:ℝ)^(a+k) * ‖Z i - Y i‖ ≤ 1)
    (hX : ∀ i j (m n : ℕ), ‖X i-X j‖ ≤
       2 * ‖(Y i + m • h) - (Y j + n • h)‖) :
    p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ Y) + k * Real.log b ≤
    (p.prod (epUniform (Fin (b^k)))).Hc
      (fun i => epCell b (a+k) (Z i.1 + i.2.val • h))
      (fun i => epCell b a (Z i.1 + i.2.val • h)) +
      d * Real.log 15 + e * Real.log 13 := by
  let M := b^k
  have hm : 0 < M := Nat.pow_pos hb
  let : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  let q := epUniform (Fin M)
  let r := p.prod q
  have hq : q.mass = 1 := epLaw.mass_uniform _
  have hr : r.mass = 1 := by rw [show r = p.prod q by rfl,epLaw.mass_prod,hp,hq,one_mul]
  let T (i : Ω × Fin M) := Z i.1 + i.2.val • h
  let F := epCell b (a+k) ∘ T
  let C := epCell b a ∘ T
  let G (i : Ω × Fin M) := epCell b (a+k) (X i.1)
  let A (i : Ω × Fin M) := epCell b a (Y i.1)
  have he : r.Hc G A = p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ Y) := by
    exact (p.Hc_prod_fst q (epCell b (a+k) ∘ X) (epCell b a ∘ Y)).trans
      (by rw [hq,one_mul])
  have hf : r.Hc F Prod.fst = k * Real.log b := by
    rw [show r = p.prod q by rfl, p.Hc_prod_fiber]
    have hi (i : Ω) : q.H (fun j => F (i,j)) = k * Real.log b := by
      have hhg := epLaw.H_uniform_inj (fun j : Fin M => F (i,j))
        (ep_grid_shift_inj (Z i) h hh M)
      rw [Fintype.card_fin] at hhg
      exact hhg.trans (show Real.log ((b^k:ℕ):ℝ) = _ by rw [Nat.cast_pow, Real.log_pow])
    simp only [hi,p.E_const,hp,one_mul]
  have hc : r.Hc C A ≤ d * Real.log 15 := by
    have hg (i : Ω × Fin M) (_ : 0 < r.w i) :
        (b:ℝ)^a * ‖T i - Y i.1‖ ≤ ((3:ℕ):ℝ) := by
      have hu : (b:ℝ)^a * ‖Z i.1 - Y i.1‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast hb : (1:ℝ) ≤ b) (Nat.le_add_right a k))
          (norm_nonneg _)).trans (hZ i.1)
      have hm' : (i.2.val:ℝ) ≤ (b:ℝ)^k := by
        exact_mod_cast (show i.2.val ≤ b^k from i.2.isLt.le)
      have ht : (b:ℝ)^a * ‖i.2.val • h‖ ≤ 2 := by
        rw [ep_vmul_norm]
        rw [pow_add,mul_assoc] at hh'
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm' (norm_nonneg h)) (by positivity)).trans hh'
      have hl := mul_le_mul_of_nonneg_left (norm_add_le (Z i.1 - Y i.1) (i.2.val • h))
        (by positivity : 0 ≤ (b:ℝ)^a)
      rw [show Z i.1 - Y i.1 + i.2.val • h = T i - Y i.1 by unfold T; abel] at hl
      push_cast
      linarith
    have ht := r.Hc_cell_of_close T (fun i => Y i.1) hg
    rw [hr,one_mul] at ht
    norm_num at ht
    exact ht
  have hg : r.Hc G F ≤ e * Real.log 13 := by
    have hg' (i j : Ω × Fin M) (_ : 0 < r.w i) (_ : 0 < r.w j) (hij : F i = F j) :
        (b:ℝ)^(a+k) * ‖X i.1 - X j.1‖ ≤ ((6:ℕ):ℝ) := by
      let S (i : Ω × Fin M) := Y i.1 + i.2.val • h
      have hnear (u : Ω × Fin M) : (b:ℝ)^(a+k) * ‖T u - S u‖ ≤ 1 := by
        unfold T S
        rw [add_sub_add_right_eq_sub]
        exact hZ _
      have htr : ‖S i - S j‖ ≤ ‖T i - S i‖ + ‖T i - T j‖ + ‖T j - S j‖ := by
        rw [norm_sub_rev (T i) (S i)]
        simp only [← dist_eq_norm]
        exact (dist_triangle _ (T j) _).trans (add_le_add (dist_triangle _ (T i) _) le_rfl)
      have hd : (b:ℝ)^(a+k) * ‖T i-T j‖ < 1 := epCell_close hij
      have hx : ‖X i.1 - X j.1‖ ≤ 2 * ‖S i - S j‖ := hX _ _ _ _
      have ht := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ (b:ℝ)^(a+k))
      have hu := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (b:ℝ)^(a+k))
      push_cast
      linarith [hnear i,hnear j]
    have ht := r.Hc_cell_le (fun i => X i.1) F hg'
    rw [hr,one_mul] at ht
    norm_num at ht
    exact ht
  have href : r.Ref Prod.fst (epJoint A G) := by
    intro i j _ _ h
    simp [epJoint_apply,A,G,h]
  have hi := r.Hc_split F G A
  have hj := r.Hc_antitone F href
  have hk := r.Hc_le_change F A C
  rw [← he,← hf]
  change _ ≤ r.Hc F C + _ + _
  exact (add_le_add le_rfl hj).trans
    (hi.trans (add_le_add (hk.trans (add_le_add le_rfl hc)) hg))

end EPGridLine

section EPGridGain
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] {b n d e L : ℕ}

noncomputable def epGridError (d e : ℕ) : ℝ :=
  d * Real.log 15 + e * Real.log 13 + 2*d * Real.log 7 + Real.log 2

noncomputable def epGridLoss (b d k : ℕ) : ℝ :=
  Real.log 2 + d * (Real.log 3 + k * Real.log b)

lemma epGridLoss_nn (b d k : ℕ) : 0 ≤ epGridLoss b d k := by
  unfold epGridLoss
  have := Real.log_natCast_nonneg b
  have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  positivity

lemma epLaw.near_iter_shift {p : epLaw Ω} (Y : Ω → epV d) (h : epV d) {ε : ℝ}
    (ht : ∀ c, (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L Y c)
      (epShiftVar b n L Y (c+h)) ε) (m : ℕ) (c : epV d) :
    (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b n L Y c)
      (epShiftVar b n L Y (c + m • h)) (m*ε) := by
  induction m with
  | zero =>
    rw [zero_smul,add_zero,Nat.cast_zero,zero_mul]
    exact epLaw.near_refl _ _
  | succ m ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact ih.trans (ht _)

lemma epLaw.Hc_grid_line (p : epLaw Ω) (hp : p.mass = 1)
    (hb : 0 < b) (hL : 0 < L) (a k : ℕ) (X : Ω → epV e) (Y : Ω → epV d) (h : epV d)
    (hh : 1 ≤ (b:ℝ)^(a+k) * ‖h‖) (hh' : (b:ℝ)^(a+k) * ‖h‖ ≤ 2)
    (hX : ∀ i j (m n : ℕ), ‖X i-X j‖ ≤
       2 * ‖(Y i + m • h) - (Y j + n • h)‖)
    {ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ c, (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b (a+k) L Y c)
      (epShiftVar b (a+k) L Y (c+h)) ε) :
    p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ Y) + k * Real.log b ≤
    p.Hc (epCell b (a+k) ∘ Y) (epCell b a ∘ Y) +
      epGridError d e + (b:ℝ)^k * ε * epGridLoss b d k := by
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let u := epUniform (Fin L)
  let q := epSmLaw p L
  have hu : u.mass = 1 := epLaw.mass_uniform _
  have hq : q.mass = 1 := by rw [show q = p.prod u from rfl,epLaw.mass_prod,hp,hu,one_mul]
  let Z (i : Ω × Fin L) := Y i.1 + epSmShift d b (a+k) i.2
  let X' (i : Ω × Fin L) := X i.1
  let Y' (i : Ω × Fin L) := Y i.1
  have hz (i : Ω × Fin L) : (b:ℝ)^(a+k) * ‖Z i - Y' i‖ ≤ 1 := by
    unfold Z Y'
    rw [add_sub_cancel_left]
    exact epSmShift_bound hb _ _ _
  have hg (i j : Ω × Fin L) (m n : ℕ) : ‖X' i - X' j‖ ≤
      2 * ‖(Y' i+m • h) - (Y' j+n • h)‖ := hX _ _ _ _
  have ha := q.Hc_grid_line_lower hq hb a k X' Y' Z h hh hh' hz hg
  have hx : q.Hc (epCell b (a+k) ∘ X') (epCell b a ∘ Y') =
      p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ Y) :=
    (p.Hc_prod_fst u (epCell b (a+k) ∘ X) (epCell b a ∘ Y)).trans (by rw [hu,one_mul])
  have hy : q.Hc (epCell b (a+k) ∘ Y') (epCell b a ∘ Y') =
      p.Hc (epCell b (a+k) ∘ Y) (epCell b a ∘ Y) :=
    (p.Hc_prod_fst u (epCell b (a+k) ∘ Y) (epCell b a ∘ Y)).trans (by rw [hu,one_mul])
  have hc := q.Hc_adjacent hq Z Y' hb a k (K:=1) (fun i _ => by simpa using hz i)
  rw [hy] at hc
  norm_num at hc
  rw [hx] at ha
  let T (i : (Ω × Fin L) × Fin (b^k)) := Z i.1 + i.2.val • h
  let r := q.prod (epUniform (Fin (b^k)))
  have ht' : r.Near q (epCell b (a+k) ∘ T) (epCell b (a+k) ∘ Z) ((b:ℝ)^k*ε) := by
    have hh := epLaw.near_iter_avg Y h he ht (M:=b^k) (Nat.pow_pos hb)
    rw [Nat.cast_pow] at hh
    have heq : (fun i : (Ω × Fin L) × Fin (b^k) =>
        epShiftVar b (a+k) L Y (i.2.val • h) i.1) = epCell b (a+k) ∘ T := by
      ext i
      unfold epShiftVar epSmVar epSm
      simp only [Function.comp_apply,T,Z,add_right_comm]
    have heq' : epShiftVar b (a+k) L Y 0 = epCell b (a+k) ∘ Z := by
      ext i
      unfold epShiftVar epSmVar epSm
      simp only [Function.comp_apply,Z,add_zero]
    rw [heq,heq'] at hh
    exact hh
  have hi := r.Hc_near_cells q hq hb T Z a k ht'
  change _ ≤ r.Hc (epCell b (a+k) ∘ T) (epCell b a ∘ T) + _ + _ at ha
  unfold epGridError epGridLoss
  linarith

lemma ep_grid_scale_shift {h : epV d} {R : ℕ} (hh : 1 ≤ R*((b:ℝ)^n * ‖h‖))
    (hh' : (b:ℝ)^n * ‖h‖ ≤ 1) :
    ∃ m : ℕ, m ≤ R ∧ 1 ≤ (b:ℝ)^n * ‖m • h‖ ∧ (b:ℝ)^n * ‖m • h‖ ≤ 2 := by
  let s := (b:ℝ)^n * ‖h‖
  have hs : 0 < s := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hh) (by positivity)
  have he : 1/s ≤ R := (div_le_iff₀ hs).mpr hh
  refine ⟨⌈1/s⌉₊, Nat.ceil_le.mpr he,?_,?_⟩
  · rw [ep_vmul_norm,mul_left_comm]
    exact (div_le_iff₀ hs).mp (Nat.le_ceil _)
  · rw [ep_vmul_norm,mul_left_comm]
    refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 1/s)).le hs.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ hs.ne',one_mul]
    change 1 + (b:ℝ)^n * ‖h‖ ≤ 2
    linarith

lemma epLaw.Hc_grid_gain (p : epLaw Ω) (hp : p.mass = 1)
    (hb : 0 < b) (hL : 0 < L) (a k : ℕ) (X : Ω → epV e) (Y : Ω → epV d) (h : epV d)
    {R : ℕ} (hh : 1 ≤ R*((b:ℝ)^(a+k) * ‖h‖)) (hh' : (b:ℝ)^(a+k) * ‖h‖ ≤ 1)
    (hX : ∀ i j (m n : ℕ), ‖X i-X j‖ ≤
       2 * ‖(Y i + m • h) - (Y j + n • h)‖)
    {ε τ : ℝ} (he : 0 ≤ ε) (he' : (b:ℝ)^k * (R*ε) ≤ τ)
    (ht : ∀ c, (epSmLaw p L).Near (epSmLaw p L) (epShiftVar b (a+k) L Y c)
      (epShiftVar b (a+k) L Y (c+h)) ε) :
    p.Hc (epCell b (a+k) ∘ X) (epCell b a ∘ Y) + k * Real.log b ≤
    p.Hc (epCell b (a+k) ∘ Y) (epCell b a ∘ Y) +
      epGridError d e + τ * epGridLoss b d k := by
  obtain ⟨m,hm,hg,hg'⟩ := ep_grid_scale_shift hh hh'
  have hu (i j : Ω) (l r : ℕ) : ‖X i-X j‖ ≤
       2 * ‖(Y i + l • m • h) - (Y j + r • m • h)‖ := by
    rw [← mul_smul,← mul_smul]
    exact hX _ _ _ _
  have hv := p.Hc_grid_line hp hb hL a k X Y (m • h) hg hg' hu
    (by positivity : 0 ≤ m*ε) (epLaw.near_iter_shift Y h ht m)
  refine hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (epGridLoss_nn _ _ _)))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) he) (by positivity)).trans he'

end EPGridGain

section EPGridBranches
open Finset
open scoped Classical
variable {Ω A B : Type*} [Fintype Ω] {b n d : ℕ}

lemma epLaw.H_le_split (p : epLaw Ω) (hp : p.mass = 1)
    (X : Ω → A) (Y : Ω → Bool) {M N δ : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hX : ((p.vals X).card:ℝ) ≤ M)
    (hg : (((p.slice Y false).vals X).card:ℝ) ≤ N)
    (hy : p.atom Y true ≤ δ) :
    p.H X ≤ Real.log 2 + Real.log N + δ * Real.log M := by
  have hh : p.H Y ≤ Real.log 2 := by simpa [hp] using p.H_le_fintype Y
  have hu : p.Hc X Y ≤ Real.log N + δ * Real.log M := by
    rw [Hc_eq_sum]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => epLaw.H_nn _ _)).trans ?_
    rw [Fintype.sum_bool]
    have ha := (p.slice Y false).H_le_card X (zero_lt_one.trans_le hN) hg
    have hc : (((p.slice Y true).vals X).card:ℝ) ≤ M :=
      (Nat.cast_le.mpr (card_le_card (p.vals_slice_subset Y X true))).trans hX
    have hb := (p.slice Y true).H_le_card X (zero_lt_one.trans_le hM) hc
    rw [mass_slice] at ha hb
    have hl := mul_le_mul_of_nonneg_right hy (Real.log_nonneg hM)
    have hq := mul_le_mul_of_nonneg_right ((p.atom_le_mass Y false).trans_eq hp)
      (Real.log_nonneg hN)
    linarith
  linarith [p.H_le_add_Hc X Y]

lemma epLaw.small_atoms (p : epLaw Ω) (Z : Ω → B)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) (hz : ((p.vals Z).card:ℝ) ≤ M) :
    p.atom (fun i => decide (p.atom Z (Z i) < δ/M)) true ≤ δ := by
  let f (z : B) : ℝ := if p.atom Z z < δ/M then 1 else 0
  have he : p.atom (fun i => decide (p.atom Z (Z i) < δ/M)) true =
      p.E (fun i => f (Z i)) := by
    rw [atom_eq_E]
    simp [f]
  rw [he,E_eq_sum]
  calc
    _ ≤ ∑ _ ∈ p.vals Z, δ/M := by
      apply sum_le_sum
      intro z _
      unfold f
      split
      · simpa using le_of_lt (by assumption : p.atom Z z < δ/M)
      · rw [mul_zero]
        exact div_nonneg hδ hM.le
    _ ≤ δ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hz (div_nonneg hδ hM.le)).trans_eq
        (mul_div_cancel₀ _ hM.ne')

lemma epLaw.exists_heavy (p : epLaw Ω) (hp : p.mass = 1)
    (Z : Ω → B) {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hz : ((p.vals Z).card:ℝ) ≤ M) :
    ∃ i, 0 < p.w i ∧ δ/M ≤ p.atom Z (Z i) := by
  by_contra! h
  have ht := p.small_atoms Z hM hδ hz
  rw [atom_eq_E] at ht
  have hv : p.E (fun _ => 1) ≤ δ := by
    refine le_trans ?_ ht
    apply E_mono
    intro i hi
    simp [h i hi]
  rw [E_const,hp] at hv
  linarith

lemma epLaw.cell_card_local (p : epLaw Ω) (X : Ω → epV d)
    (hb : 0 < b) (n k : ℕ)
    (hc : ∀ i j, 0 < p.w i → 0 < p.w j → epCell b n (X i) = epCell b n (X j)) :
    ((p.vals (epCell b (n+k) ∘ X)).card:ℝ) ≤ (3*(b:ℝ)^k)^d := by
  by_cases hh : ∃ i, 0 < p.w i
  · obtain ⟨i,hi⟩ := hh
    have he := p.cell_children X b n k hb _ (p.mem_vals_of_pos (epCell b n ∘ X) hi)
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans he
    intro z hz
    obtain ⟨j,hj,rfl⟩ := p.mem_vals.mp hz
    exact epLaw.mem_vals_of_pos _ _ (by rw [slice_pos]; exact ⟨hc j i hj hi,hj⟩)
  · have he : p.vals (epCell b (n+k) ∘ X) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨i,hi,_⟩ := p.mem_vals.mp hy
      exact hh ⟨i,hi⟩
    rw [he,card_empty,Nat.cast_zero]
    positivity

noncomputable def epBrThreshold (b d l : ℕ) (δ : ℝ) :=
  Real.log 2 + d * Real.log 3 + δ * (d * (Real.log 3 + l * Real.log b))

noncomputable def epBrWeight (b d r : ℕ) (δ : ℝ) :=
  δ / (3*(b:ℝ)^r)^d

lemma epLaw.cell_large_pair (p : epLaw Ω) (hp : p.mass = 1)
    (X : Ω → epV d) (hb : 0 < b) (n l r : ℕ)
    (hc : ∀ i j, 0 < p.w i → 0 < p.w j → epCell b n (X i) = epCell b n (X j))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (h : epBrThreshold b d l δ < p.H (epCell b (n+l) ∘ X)) :
    ∃ i j, 0 < p.w i ∧ 0 < p.w j ∧
      epBrWeight b d r δ ≤ p.atom (epCell b (n+r) ∘ X) (epCell b (n+r) (X i)) ∧
      epBrWeight b d r δ ≤ p.atom (epCell b (n+r) ∘ X) (epCell b (n+r) (X j)) ∧
      1 ≤ ((b^l:ℕ):ℝ)*((b:ℝ)^n * ‖X j-X i‖) ∧ (b:ℝ)^n * ‖X j-X i‖ ≤ 1 := by
  let M := (3*(b:ℝ)^r)^d
  let Z := epCell b (n+r) ∘ X
  have hm : 0 < M := by unfold M; positivity
  have hz : ((p.vals Z).card:ℝ) ≤ M := p.cell_card_local X hb n r hc
  obtain ⟨i,hi,hw⟩ := p.exists_heavy hp Z hm hδ hδ' hz
  have hu (j : Ω) (hj : 0 < p.w j) : (b:ℝ)^n * ‖X j-X i‖ ≤ 1 :=
    (epCell_close (hc j i hj hi)).le
  by_cases he : ∃ j, 0 < p.w j ∧ δ/M ≤ p.atom Z (Z j) ∧
      1 ≤ ((b^l:ℕ):ℝ)*((b:ℝ)^n * ‖X j-X i‖)
  · obtain ⟨j,hj,hw',hij⟩ := he
    exact ⟨i,j,hi,hj,hw,hw',hij,hu j hj⟩
  let Y (j : Ω) := decide (p.atom Z (Z j) < δ/M)
  have he' : ((p.slice Y false).vals (epCell b (n+l) ∘ X)) ⊆
      epBox 1 (epCell b (n+l) (X i)) := by
    intro z hz'
    obtain ⟨j,hj,rfl⟩ := (p.slice Y false).mem_vals.mp hz'
    rw [slice_pos] at hj
    have hhj : δ/M ≤ p.atom Z (Z j) := by simpa [Y] using hj.1
    have hd := not_le.mp (fun hdist => he ⟨j,hj.2,hhj,hdist⟩)
    apply epCell_mem_box
    rw [Nat.cast_one,pow_add,mul_comm ((b:ℝ)^n),mul_assoc]
    simpa only [Nat.cast_pow] using hd.le
  have hf : (((p.slice Y false).vals (epCell b (n+l) ∘ X)).card : ℝ) ≤ (3:ℝ)^d := by
    have hh := card_le_card he'
    rw [epBox_card] at hh
    exact_mod_cast hh
  have ht := p.H_le_split hp _ Y (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by norm_num : (1:ℝ) ≤ 3) (one_le_pow₀ (by exact_mod_cast hb))))
    (one_le_pow₀ (by norm_num)) (p.cell_card_local X hb n l hc) hf
    (p.small_atoms Z hm hδ hz)
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity),
    Real.log_pow] at ht
  exact False.elim (h.not_ge ht)

end EPGridBranches

section EPShiftAxis
open Finset
open scoped Classical
variable {d D : ℕ}

noncomputable def epAxis (j : Fin (d+1)) (u : epV (d+1)) :
    epV (d+1) →L[ℝ] epV d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => x (j.succAbove i) - x j * u (j.succAbove i)
    map_add' := by
      intro x y
      ext i
      simp only [Pi.add_apply]
      ring
    map_smul' := by
      intro t x
      ext i
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      ring }

lemma epAxis_apply (j : Fin (d+1)) (u x : epV (d+1)) (i : Fin d) :
    epAxis j u x i = x (j.succAbove i) - x j * u (j.succAbove i) := rfl

lemma epAxis_surj (j : Fin (d+1)) (u : epV (d+1)) :
    Function.Surjective (epAxis j u) := by
  intro x
  refine ⟨j.insertNth (α:=fun _ => ℝ) 0 x,?_⟩
  ext i
  simp [epAxis_apply]

lemma epAxis_lipschitz (j : Fin (d+1)) (u v : epV (d+1)) :
    ‖epAxis j u - epAxis j v‖ ≤ ‖u-v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [sub_apply,Pi.sub_apply,epAxis_apply,epAxis_apply]
  have he : x (j.succAbove i) - x j * u (j.succAbove i) -
      (x (j.succAbove i) - x j * v (j.succAbove i)) = -((u-v) (j.succAbove i) * x j) := by
    simp only [Pi.sub_apply]
    ring
  rw [he,norm_neg,norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (by positivity) (by positivity)

lemma epAxis_continuous (j : Fin (d+1)) : Continuous (epAxis j) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using epAxis_lipschitz j u v

lemma epAxis_norm (j : Fin (d+1)) {u : epV (d+1)} (hu : ‖u‖ ≤ 1) :
    ‖epAxis j u‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [epAxis_apply,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ _).trans hu)).trans
    (norm_le_pi_norm _ _)

lemma epAxis_ker (h : epV (d+1)) (hn : h ≠ 0) :
    ∃ (j : Fin (d+1)) (u : epV (d+1)), ‖u‖ ≤ 1 ∧ epAxis j u h = 0 := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ‖h j‖) univ_nonempty
  have he : ‖h‖ ≤ ‖h j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => hj i (mem_univ i))
  have hm : h j ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_le he)
  let u := fun i => h i / h j
  refine ⟨j,u,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [show u i = h i / h j from rfl,norm_div]
    exact (div_le_one (norm_pos_iff.mpr hm)).mpr (hj i (mem_univ i))
  · ext i
    rw [epAxis_apply]
    unfold u
    rw [mul_div_cancel₀ _ hm,sub_self,Pi.zero_apply]

lemma epAxis_cancels (j : Fin (d+1)) {u h : epV (d+1)}
    (hu : ‖u‖ ≤ 1) (hh : epAxis j u h = 0)
    (x y : epV (d+1)) (m n : ℕ) :
    ‖epAxis j u x - epAxis j u y‖ ≤ 2 * ‖(x + m • h) - (y + n • h)‖ := by
  have hg := epAxis_norm j hu
  have ht := ((epAxis j u).le_opNorm ((x + m • h) - (y + n • h))).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  simpa only [map_sub,map_add,map_nsmul,hh,smul_zero,add_zero] using ht

end EPShiftAxis

section EPProjectMove
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] {b n d l r k : ℕ}

noncomputable def epBrNoise (b d r : ℕ) : ℝ :=
  (8 + 6*d) * ((b:ℝ)^r)⁻¹

noncomputable def epBrInfo (b d r : ℕ) (δ : ℝ) : ℝ :=
  epBrWeight b d r δ * ((b:ℝ)^r)⁻¹ ^ 2

lemma epBrInfo_pos (hb : 0 < b) (d r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    0 < epBrInfo b d r δ := by
  unfold epBrInfo epBrWeight
  positivity

lemma epBrNoise_small (hb : 1 < b) (d l k : ℕ) {τ : ℝ} (ht : 0 < τ) :
    ∃ r : ℕ, l ≤ r ∧ (b:ℝ)^k * (((b^l:ℕ):ℝ) * epBrNoise b d r) ≤ τ := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt
    ((b:ℝ)^k * (((b^l:ℕ):ℝ) * (8+6*d)) / τ) hb'
  refine ⟨l+s,Nat.le_add_right _ _,?_⟩
  have ht' := hs.le.trans (pow_le_pow_right₀ hb'.le (Nat.le_add_left s l))
  rw [div_le_iff₀ ht] at ht'
  unfold epBrNoise
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [mul_assoc]
  exact ht'.trans_eq (mul_comm _ _)

lemma epLaw.near_prefix (p : epLaw Ω) (hp : p.mass = 1) (hb : 0 < b)
    (A B X : Ω → epV d) {δ : ℝ}
    (hX : ∀ i, 0 < p.w i → (b:ℝ)^(n+r) * ‖X i-(A i + B i)‖ ≤ 1)
    (hi : p.I (epCell b (n+r) ∘ A) X + p.I (epCell b (n+r) ∘ A) B ≤ epBrInfo b d r δ)
    {i j : Ω}
    (hi' : 0 < p.w i) (hj' : 0 < p.w j)
    (hwi : epBrWeight b d r δ ≤ p.atom (epCell b (n+r) ∘ A) (epCell b (n+r) (A i)))
    (hwj : epBrWeight b d r δ ≤ p.atom (epCell b (n+r) ∘ A) (epCell b (n+r) (A j)))
    (c : epV d) :
    (epSmLaw p (b^r)).Near (epSmLaw p (b^r))
      (epShiftVar b n (b^r) B c) (epShiftVar b n (b^r) B (c + (A j-A i)))
      (epBrNoise b d r) := by
  let Z := epCell b (n+r) ∘ A
  let t := ((b:ℝ)^r)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hc (z : epZ d) (hw : epBrWeight b d r δ ≤ p.atom Z z) :
      p.I Z X ≤ p.atom Z z * t^2 ∧ p.I Z B ≤ p.atom Z z * t^2 := by
    have hu : p.I Z X + p.I Z B ≤ p.atom Z z * t^2 :=
      hi.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
    constructor <;> linarith [p.I_nn Z X,p.I_nn Z B]
  have hv (u v : Ω) (hu : 0 < p.w u) (he : Z u = Z v) :
      (b:ℝ)^n * ‖X u - (B u + A v)‖ ≤ 2*t := by
    have hg : (b:ℝ)^(n+r) * ‖A u - A v‖ < 1 := epCell_close he
    have hx : ‖X u - (B u + A v)‖ ≤ ‖X u - (A u + B u)‖ + ‖A u-A v‖ := by
      have hh := dist_triangle (X u) (A u + B u) (B u + A v)
      simp only [dist_eq_norm,add_comm (B u) (A v),add_sub_add_right_eq_sub] at hh
      rw [add_comm (B u) (A v)]
      exact hh
    unfold t
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (b:ℝ)^(n+r))
    have hh := hX u hu
    rw [pow_add] at hm hh hg
    linarith
  obtain ⟨hiX,hiB⟩ := hc (Z i) hwi
  obtain ⟨hjX,hjB⟩ := hc (Z j) hwj
  have hL : 0 < b^r := Nat.pow_pos hb
  have hh := epLaw.near_step hp hb hL X B Z (A i) (A j)
    (p.mem_vals_of_pos Z hi') (p.mem_vals_of_pos Z hj') ht hiX hiB hjX hjB
    (fun u => hv u i) (fun u => hv u j) c
  apply hh.mono
  unfold epBrNoise t
  rw [Nat.cast_pow]
  linarith

lemma epLaw.project_move (p : epLaw Ω) (hp : p.mass = 1) (hb : 0 < b)
    (a k l r : ℕ) {δ τ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hr : (b:ℝ)^k * (((b^l:ℕ):ℝ) * epBrNoise b (d+1) r) ≤ τ)
    (A B X : Ω → epV (d+1))
    (hX : ∀ i, 0 < p.w i → (b:ℝ)^(a+k+r) * ‖X i-(A i + B i)‖ ≤ 1)
    (hc : ∀ i j, 0 < p.w i → 0 < p.w j → epCell b (a+k) (A i) = epCell b (a+k) (A j))
    (h : epBrThreshold b (d+1) l δ < p.H (epCell b (a+k+l) ∘ A))
    (hi : p.I (epCell b (a+k+r) ∘ A) X + p.I (epCell b (a+k+r) ∘ A) B ≤
      epBrInfo b (d+1) r δ) :
    ∃ (j : Fin (d+1)) (u : epV (d+1)), ‖u‖ ≤ 1 ∧
    p.Hc (epCell b (a+k) ∘ epAxis j u ∘ B) (epCell b a ∘ B) + k * Real.log b ≤
    p.Hc (epCell b (a+k) ∘ B) (epCell b a ∘ B) +
      epGridError (d+1) d + τ * epGridLoss b (d+1) k := by
  obtain ⟨i,j,hi',hj',hwi,hwj,he,he'⟩ :=
    p.cell_large_pair hp A hb (a+k) l r hc hd hd' h
  have hn : A j - A i ≠ 0 := by
    intro hn
    norm_num [hn] at he
  obtain ⟨q,u,hu,hu'⟩ := epAxis_ker _ hn
  refine ⟨q,u,hu,?_⟩
  have hL : 0 < b^r := Nat.pow_pos hb
  have ht : 0 ≤ epBrNoise b (d+1) r := by unfold epBrNoise; positivity
  exact p.Hc_grid_gain hp hb hL a k (epAxis q u ∘ B) B (A j-A i) he he'
    (fun s t => epAxis_cancels q hu hu' (B s) (B t)) ht hr
    (p.near_prefix hp hb A B X hX hi hi' hj' hwi hwj)

end EPProjectMove

section EPProjectAverage
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] {b d : ℕ}

noncomputable def epBrMax (b d l : ℕ) :=
  d * (Real.log 3 + l * Real.log b)

lemma epBrThreshold_nn (b d l : ℕ) {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ epBrThreshold b d l δ := by
  unfold epBrThreshold
  have := Real.log_natCast_nonneg b
  have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  positivity

lemma epLaw.project_linear (p : epLaw Ω) (hp : 0 < p.mass) (hb : 0 < b)
    (a k l r : ℕ) {δ τ γ c J : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hr : (b:ℝ)^k * (((b^l:ℕ):ℝ) * epBrNoise b (d+1) r) ≤ τ)
    (hγ : 0 ≤ γ) (hcc : 0 ≤ c)
    (hcγ : γ * epBrMax b (d+1) l ≤ c * epBrInfo b (d+1) r δ)
    (A B X : Ω → epV (d+1))
    (hX : ∀ i, 0 < p.w i → (b:ℝ)^(a+k+r) * ‖X i-(A i + B i)‖ ≤ 1)
    (hc : ∀ i j, 0 < p.w i → 0 < p.w j → epCell b (a+k) (A i) = epCell b (a+k) (A j))
    (hB : J ≤ p.Hc (epCell b (a+k) ∘ B) (epCell b a ∘ B))
    (hP : ∀ (j : Fin (d+1)) (u : epV (d+1)), ‖u‖ ≤ 1 →
      J + p.mass * (γ * epBrMax b (d+1) l + epGridError (d+1) d + τ * epGridLoss b (d+1) k) ≤
      p.Hc (epCell b (a+k) ∘ epAxis j u ∘ B) (epCell b a ∘ B) + p.mass * (k * Real.log b)) :
    J + γ * (p.H (epCell b (a+k+l) ∘ A) - p.mass * epBrThreshold b (d+1) l δ) ≤
    p.Hc (epCell b (a+k) ∘ B) (epCell b a ∘ B) + c *
      (p.I (epCell b (a+k+r) ∘ A) X + p.I (epCell b (a+k+r) ∘ A) B) := by
  let V := epCell b (a+k+l) ∘ A
  let Z := epCell b (a+k+r) ∘ A
  have hn := mul_nonneg hcc (add_nonneg (p.I_nn Z X) (p.I_nn Z B))
  have hl : 0 ≤ γ * (p.mass * epBrThreshold b (d+1) l δ) :=
    mul_nonneg hγ (mul_nonneg hp.le (epBrThreshold_nn _ _ _ hd))
  have hu : p.H V ≤ p.mass * epBrMax b (d+1) l := by
    have hh := p.H_le_card _ (by positivity : 0 < (3*(b:ℝ)^l)^(d+1))
      (p.cell_card_local A hb (a+k) l hc)
    rw [Real.log_pow,Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity),Real.log_pow] at hh
    exact hh
  have hs := mul_le_mul_of_nonneg_left hu hγ
  change J + γ * (p.H V - _) ≤ _ + c * (p.I Z X + p.I Z B)
  by_cases hh : epBrThreshold b (d+1) l δ < p.norm.H V
  · by_cases hi : p.norm.I Z X + p.norm.I Z B ≤ epBrInfo b (d+1) r δ
    · have hX' (i : Ω) (hi : 0 < p.norm.w i) := hX i ((p.norm_pos hp _).mp hi)
      have hc' (i j : Ω) (hi : 0 < p.norm.w i) (hj : 0 < p.norm.w j) :=
        hc i j ((p.norm_pos hp _).mp hi) ((p.norm_pos hp _).mp hj)
      obtain ⟨j,u,hu',hv⟩ := p.norm.project_move (p.mass_norm hp) hb a k l r hd hd' hr
        A B X hX' hc' hh hi
      have hw := mul_le_mul_of_nonneg_left hv hp.le
      simp only [Hc_norm,mul_add,mul_inv_cancel_left₀ hp.ne'] at hw
      linarith only [hP j u hu',hw,hl,hs,hn]
    · rw [I_norm,I_norm,← mul_add,inv_mul_eq_div,not_le,lt_div_iff₀ hp] at hi
      have h1 := mul_le_mul_of_nonneg_left hcγ hp.le
      have h2 := mul_le_mul_of_nonneg_left hi.le hcc
      linarith only [hs,h1,h2,hl,hB]
  · rw [H_norm,inv_mul_eq_div,not_lt,div_le_iff₀ hp] at hh
    have h1 := mul_le_mul_of_nonneg_left hh hγ
    linarith only [h1,hB,hn]

lemma epLaw.project_average (p : epLaw Ω) (hb : 0 < b)
    (a k l r : ℕ) {δ τ γ c : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hr : (b:ℝ)^k * (((b^l:ℕ):ℝ) * epBrNoise b (d+1) r) ≤ τ)
    (hγ : 0 ≤ γ) (hcc : 0 ≤ c)
    (hcγ : γ * epBrMax b (d+1) l ≤ c * epBrInfo b (d+1) r δ)
    (A B X : Ω → epV (d+1)) (J : epZ (d+1) → ℝ)
    (hX : ∀ i, 0 < p.w i → (b:ℝ)^(a+k+r) * ‖X i-(A i + B i)‖ ≤ 1)
    (hB : ∀ z ∈ p.vals (epCell b (a+k) ∘ A), J z ≤
      (p.slice (epCell b (a+k) ∘ A) z).Hc (epCell b (a+k) ∘ B) (epCell b a ∘ B))
    (hP : ∀ z ∈ p.vals (epCell b (a+k) ∘ A),
      ∀ (j : Fin (d+1)) (u : epV (d+1)), ‖u‖ ≤ 1 →
      J z + p.atom (epCell b (a+k) ∘ A) z *
        (γ * epBrMax b (d+1) l + epGridError (d+1) d + τ * epGridLoss b (d+1) k) ≤
      (p.slice (epCell b (a+k) ∘ A) z).Hc
        (epCell b (a+k) ∘ epAxis j u ∘ B) (epCell b a ∘ B) +
        p.atom (epCell b (a+k) ∘ A) z * (k * Real.log b)) :
    (∑ z ∈ p.vals (epCell b (a+k) ∘ A), J z) +
      γ * (p.Hc (epCell b (a+k+l) ∘ A) (epCell b (a+k) ∘ A) -
        p.mass * epBrThreshold b (d+1) l δ) ≤
    p.Hc (epCell b (a+k) ∘ B) (epCell b a ∘ B) + c *
      (p.Ic (epCell b (a+k+r) ∘ A) X (epCell b (a+k) ∘ A) +
       p.Ic (epCell b (a+k+r) ∘ A) B (epCell b (a+k) ∘ A)) := by
  let V := epCell b (a+k) ∘ A
  have ha (z : epZ (d+1)) (hz : z ∈ p.vals V) := by
    have hc (i j : Ω) (hi : 0 < (p.slice V z).w i) (hj : 0 < (p.slice V z).w j) :
        epCell b (a+k) (A i) = epCell b (a+k) (A j) := by
      exact ((p.slice_pos _ _ _).mp hi).1.trans (((p.slice_pos _ _ _).mp hj).1.symm)
    exact (p.slice V z).project_linear (p.atom_pos_of_mem hz) hb a k l r hd hd' hr
      hγ hcc hcγ A B X (fun i hi => hX i ((p.slice_pos _ _ _).mp hi).2) hc (hB z hz) (hP z hz)
  have he := sum_le_sum ha
  simp only [sum_add_distrib,← mul_sum, sum_sub_distrib, mass_slice,← sum_mul, sum_atom,
    ← Hc_eq_sum, ← Hc_joint_eq_sum, ← Ic_eq_sum] at he
  refine he.trans (add_le_add ?_ le_rfl)
  exact p.Hc_antitone _ (p.ref_snd _ _)

end EPProjectAverage

section EPEntSums
open Finset
open scoped Classical
variable {Ω A B C : Type*} [Fintype Ω] (p : epLaw Ω)

lemma epLaw.Hc_of_ref_eq (X : Ω → A) (Y : Ω → B) (h : p.Ref X Y) :
    p.Hc X Y = p.H X - p.H Y := by
  rw [Hc, p.H_eq_of_ref (p.ref_snd Y X) (h.pair (p.ref_refl _))]

lemma epLaw.Ic_of_ref_eq (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (h : p.Ref X Z) :
    p.Ic X Y Z = p.Hc Y Z - p.Hc Y X := by
  rw [Ic_symm, Ic, p.Hc_right_eq_of_ref Y (p.ref_snd Z X) (h.pair (p.ref_refl _))]

lemma epLaw.Ic_le_of_ref (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (h : p.Ref X Z) :
    p.Ic X Y Z ≤ p.I X Y := by
  rw [p.Ic_of_ref_eq X Y Z h,p.I_symm X Y,I]
  exact sub_le_sub (p.Hc_le_H _ _) le_rfl

lemma epLaw.I_of_ref_le (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (h : p.Ref X Z) :
    p.I Z Y ≤ p.I X Y := by
  rw [p.I_symm Z Y,p.I_symm X Y]
  exact p.I_le_of_ref _ h

lemma ep_sum_diff (f : ℕ → ℝ) (T k : ℕ) :
    ∑ j ∈ range T, (f (j+k) - f j) = ∑ i ∈ range k, (f (T+i) - f i) := by
  have hh := sum_range_add f k T
  rw [add_comm k T,sum_range_add f T k] at hh
  rw [sum_sub_distrib,sum_sub_distrib]
  simp only [add_comm k] at hh
  linarith

lemma ep_sum_diff_ub (f : ℕ → ℝ) (T k : ℕ) (u v : ℝ)
    (hu : ∀ i < k, u ≤ f i) (hv : ∀ i < k, f (T+i) ≤ v) :
    ∑ j ∈ range T, (f (j+k) - f j) ≤ k * (v-u) := by
  rw [ep_sum_diff]
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range k) (fun i hi =>
    sub_le_sub (hv i (mem_range.mp hi)) (hu i (mem_range.mp hi)))

lemma ep_sum_diff_lb (f : ℕ → ℝ) (T k m : ℕ) (h : T+k ≤ m)
    {D : ℝ} (_hd : 0 ≤ D)
    (hf : ∀ i j, i ≤ j → j ≤ m → f j - f i ≤ (j-i:ℝ)*D) :
    k * (f m - f 0 - (m-T:ℝ)*D) ≤ ∑ j ∈ range T, (f (j+k) - f j) := by
  rw [ep_sum_diff]
  have hg (i : ℕ) (hi : i ∈ range k) : f m - f 0 - (m-T:ℝ)*D ≤ f (T+i) - f i := by
    have := mem_range.mp hi
    have hu := hf 0 i (Nat.zero_le _) (by omega)
    have hv := hf (T+i) m (by omega) le_rfl
    push_cast at hu hv
    linarith
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hg

lemma epLaw.sum_Hc_lb (X : ℕ → Ω → A) (T k m : ℕ) (h : T+k ≤ m)
    (hr : ∀ i j, i ≤ j → j ≤ m → p.Ref (X j) (X i))
    {D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ i j, i < j → j ≤ m → p.Hc (X j) (X i) ≤ (j-i:ℝ)*D) :
    k * (p.H (X m) - p.H (X 0) - (m-T:ℝ)*D) ≤
      ∑ i ∈ range T, p.Hc (X (i+k)) (X i) := by
  have hg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) :
      p.H (X j) - p.H (X i) ≤ (j-i:ℝ)*D := by
    rcases hij.eq_or_lt with rfl|hl
    · simp
    rw [← p.Hc_of_ref_eq _ _ (hr i j hl.le hj)]
    exact hf _ _ hl hj
  refine (ep_sum_diff_lb (fun i => p.H (X i)) T k m h hd hg).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact (p.Hc_of_ref_eq _ _ (hr i (i+k) (by omega) (by omega))).symm

lemma epLaw.sum_Hc_ub (X : ℕ → Ω → A) (T k m : ℕ) (h : T+k ≤ m)
    (hr : ∀ i j, i ≤ j → j ≤ m → p.Ref (X j) (X i)) :
    ∑ i ∈ range T, p.Hc (X (i+k)) (X i) ≤ k * p.H (X m) := by
  have hg (i : ℕ) (hi : i < k) := p.H_le_of_ref (hr (T+i) m (by omega) le_rfl)
  have he := ep_sum_diff_ub (fun i => p.H (X i)) T k 0 (p.H (X m))
    (fun _ _ => p.H_nn _) hg
  rw [sub_zero] at he
  refine le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact p.Hc_of_ref_eq _ _ (hr i (i+k) (by omega) (by omega))

lemma epLaw.sum_Ic_ub (X : ℕ → Ω → A) (Y : Ω → B) (Z : Ω → C)
    (T r m : ℕ) (h : T+r ≤ m)
    (hr : ∀ i j, i ≤ j → j ≤ m → p.Ref (X j) (X i))
    (hz : ∀ i, i ≤ m → p.Ref Z (X i)) :
    ∑ i ∈ range T, p.Ic (X (i+r)) Y (X i) ≤ r * p.Ic Z Y (X 0) := by
  let f (i : ℕ) := p.Hc Y (X 0) - p.Hc Y (X i)
  have ha (i : ℕ) (hi : i < r) : 0 ≤ f i :=
    sub_nonneg.mpr (p.Hc_antitone _ (hr 0 i (by omega) (by omega)))
  have hb (i : ℕ) (hi : i < r) : f (T+i) ≤ p.Ic Z Y (X 0) := by
    rw [p.Ic_of_ref_eq _ _ _ (hz _ (by omega))]
    exact sub_le_sub_left (p.Hc_antitone _ (hz _ (by omega))) _
  have he := ep_sum_diff_ub f T r 0 _ ha hb
  rw [sub_zero] at he
  refine le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [p.Ic_of_ref_eq _ _ _ (hr i (i+r) (by omega) (by omega))]
  unfold f
  ring

end EPEntSums

section EPWindows
open Finset
open scoped Classical
variable {Ω A B : Type*}

def epWin (W : ℕ → Ω → A) (t n : ℕ) (i : Ω) : Fin n → A :=
  fun j => W (t+j.val) i

lemma epWin_eq {W : ℕ → Ω → A} {t n : ℕ} {i j : Ω} :
    epWin W t n i = epWin W t n j ↔ ∀ m < n, W (t+m) i = W (t+m) j := by
  constructor
  · intro h m hm
    exact congrFun h ⟨m,hm⟩
  · intro h
    ext x
    exact h _ x.isLt

lemma epWin_ref (p : epLaw Ω) (W : ℕ → Ω → A) {t n s k : ℕ}
    (ht : t ≤ s) (hk : s+k ≤ t+n) : p.Ref (epWin W t n) (epWin W s k) := by
  intro i j _ _ h
  rw [epWin_eq] at h ⊢
  intro u hu
  rw [show s+u=t+(s+u-t) by omega]
  exact h _ (by omega)

lemma epWin_pair (p : epLaw Ω) (W : ℕ → Ω → A) (t n k : ℕ) :
    p.Ref (epJoint (epWin W t n) (epWin W (t+n) k)) (epWin W t (n+k)) := by
  intro i j _ _ h
  simp only [epJoint_apply,Prod.mk.injEq,epWin_eq] at h
  rw [epWin_eq]
  intro m hm
  by_cases hu : m < n
  · exact h.1 _ hu
  · rw [show t+m=t+n+(m-n) by omega]
    exact h.2 _ (by omega)

lemma epWin_joint (p : epLaw Ω) (W : ℕ → Ω → A) (t n k : ℕ) :
    p.Ref (epWin W t (n+k)) (epJoint (epWin W t n) (epWin W (t+n) k)) :=
  (epWin_ref p W le_rfl (by omega)).pair (epWin_ref p W (by omega) (by omega))

variable [Fintype Ω] (p : epLaw Ω)

noncomputable def epLaw.winH (W : ℕ → Ω → A) (t n : ℕ) := p.H (epWin W t n)

noncomputable def epLaw.winG (W : ℕ → Ω → A) (t n : ℕ) :=
  p.Hc (epWin W t n) (epWin W 0 t)

lemma epLaw.winH_chain (W : ℕ → Ω → A) (t n k : ℕ) :
    p.winH W t (n+k) = p.winH W t n + p.Hc (epWin W (t+n) k) (epWin W t n) := by
  unfold winH
  rw [p.H_eq_of_ref (epWin_joint p W t n k) (epWin_pair p W t n k), p.H_chain]

lemma epLaw.winH_subadd (W : ℕ → Ω → A) (t n k : ℕ) :
    p.winH W t (n+k) ≤ p.winH W t n + p.winH W (t+n) k := by
  rw [p.winH_chain]
  exact add_le_add le_rfl (p.Hc_le_H _ _)

lemma epLaw.winH_I (W : ℕ → Ω → A) (t n k : ℕ) :
    p.I (epWin W t n) (epWin W (t+n) k) =
    p.winH W t n + p.winH W (t+n) k - p.winH W t (n+k) := by
  rw [p.winH_chain,p.I_symm,I]
  unfold winH
  ring

lemma epLaw.winG_eq (W : ℕ → Ω → A) (t n : ℕ) :
    p.winG W t n = p.winH W 0 (t+n) - p.winH W 0 t := by
  rw [p.winH_chain W 0,zero_add,add_sub_cancel_left]
  rfl

lemma epLaw.winG_add (W : ℕ → Ω → A) (t n k : ℕ) :
    p.winG W t (n+k) = p.winG W t n + p.winG W (t+n) k := by
  simp only [winG_eq,Nat.add_assoc]
  ring

lemma epLaw.winH_zero (W : ℕ → Ω → A) (t : ℕ) : p.winH W t 0 = 0 := by
  have hh : epWin W t 0 = fun _ => (Fin.elim0 : Fin 0 → A) := by
      ext _ j
      exact Fin.elim0 j
  rw [winH,hh,p.H_const]

lemma epLaw.winG_start (W : ℕ → Ω → A) (n : ℕ) :
    p.winG W 0 n = p.winH W 0 n := by simp [winG_eq,winH_zero]

lemma epLaw.winH_nn (W : ℕ → Ω → A) (t n : ℕ) : 0 ≤ p.winH W t n := p.H_nn _

lemma epLaw.winG_nn (W : ℕ → Ω → A) (t n : ℕ) : 0 ≤ p.winG W t n := p.Hc_nn _ _

lemma epLaw.winG_le (W : ℕ → Ω → A) (t n : ℕ) : p.winG W t n ≤ p.winH W t n := p.Hc_le_H _ _

lemma epLaw.winH_le [Fintype A] [Nonempty A] (W : ℕ → Ω → A) (hp : p.mass = 1) (t n : ℕ) :
    p.winH W t n ≤ n * Real.log (Fintype.card A) := by
  have he := p.H_le_fintype (epWin W t n)
  rw [hp,one_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at he
  exact he

lemma epLaw.winH_step [Fintype A] [Nonempty A] (W : ℕ → Ω → A) (hp : p.mass = 1)
    (t i j : ℕ) (hij : i ≤ j) :
    p.winH W t j - p.winH W t i ≤ (j-i:ℝ) * Real.log (Fintype.card A) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.cast_add,add_sub_cancel_left,sub_le_iff_le_add,add_comm _ (p.winH W t i)]
  exact (p.winH_subadd _ _ _ _).trans (add_le_add le_rfl (p.winH_le W hp _ _))

end EPWindows

section EPScales
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {J : ℕ}

def epPadded (W : ℕ → Ω → A) (J : ℕ) : Prop :=
  ∀ t, J ≤ t → ∀ i j, W t i = W t j

lemma ep_sum_shift_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hz : ∀ i, J ≤ i → f i = 0)
    (n : ℕ) : ∑ t ∈ range J, f (t+n) ≤ ∑ t ∈ range J, f t := by
  apply sub_nonpos.mp
  rw [← sum_sub_distrib,ep_sum_diff]
  exact sum_nonpos (fun i _ => sub_nonpos.mpr ((hz _ (Nat.le_add_right J i)).le.trans (hf _)))

lemma ep_sum_shift_abs (f : ℕ → ℝ) {C : ℝ} (hf : ∀ i, |f i| ≤ C) (J n : ℕ) :
    |(∑ t ∈ range J, f (t+n)) - ∑ t ∈ range J, f t| ≤ n * (2*C) := by
  rw [← sum_sub_distrib,ep_sum_diff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (i : ℕ) (_ : i ∈ range n) : |f (J+i) - f i| ≤ 2*C := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hu

variable (p : epLaw Ω) (W : ℕ → Ω → A)

lemma epLaw.winH_padded (hp : epPadded W J) (t n : ℕ) (ht : J ≤ t) :
    p.winH W t n = 0 := by
  have hh : p.Ref (fun _ => ()) (epWin W t n) := by
    intro i j _ _ _
    rw [epWin_eq]
    exact fun m _ => hp _ (by omega) i j
  exact le_antisymm ((p.H_le_of_ref hh).trans_eq (p.H_const _)) (p.H_nn _)

noncomputable def epLaw.sumH (J n : ℕ) := ∑ t ∈ range J, p.winH W t n

lemma epLaw.sumH_nn (J n : ℕ) : 0 ≤ p.sumH W J n := sum_nonneg (fun _ _ => p.winH_nn _ _ _)

lemma epLaw.sumH_shift (hz : epPadded W J) (s n : ℕ) :
    ∑ t ∈ range J, p.winH W (t+s) n ≤ p.sumH W J n :=
  ep_sum_shift_le (fun t => p.winH W t n) (fun _ => p.winH_nn _ _ _)
    (fun t ht => p.winH_padded W hz t n ht) s

lemma epLaw.sumH_subadd (hz : epPadded W J) (n k : ℕ) :
    p.sumH W J (n+k) ≤ p.sumH W J n + p.sumH W J k := by
  refine (sum_le_sum (s:=range J) (fun t _ => p.winH_subadd W t n k)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (p.sumH_shift W hz n k)

lemma epLaw.sumH_mul (hz : epPadded W J) (R n : ℕ) :
    p.sumH W J (R*n) ≤ R * p.sumH W J n := by
  induction R with
  | zero => simp [sumH,winH_zero]
  | succ R ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (p.sumH_subadd W hz _ _).trans (add_le_add ih le_rfl)

lemma epLaw.sum_I_mul (hz : epPadded W J) (R n : ℕ) :
    ∑ t ∈ range J, p.I (epWin W t n) (epWin W (t+n) (R*n)) ≤
      ((R:ℝ)+1) * p.sumH W J n - p.sumH W J (n+R*n) := by
  simp only [p.winH_I,sum_sub_distrib,sum_add_distrib]
  apply sub_le_sub _ le_rfl
  rw [add_mul,one_mul,add_comm ((R:ℝ) * p.sumH W J n) (p.sumH W J n)]
  exact add_le_add le_rfl ((p.sumH_shift W hz n (R*n)).trans (p.sumH_mul W hz R n))

lemma epLaw.sumH_le [Fintype A] [Nonempty A] (hp : p.mass = 1) (J n : ℕ) :
    p.sumH W J n ≤ J * (n * Real.log (Fintype.card A)) := by
  simpa only [sumH,sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range J) (fun t _ => p.winH_le W hp t n)

lemma ep_scale_search (H : ℕ → ℝ) (hH : ∀ n, 0 ≤ H n) {C ε : ℝ}
    (hu : ∀ n, H n ≤ n * C) {R : ℕ} (hR : 0 < R)
    {K : ℕ} (hK : C < K * ε) {m : ℕ} (hm : 0 < m) :
    ∃ i < K, R * H (R^i*m) - H (R * (R^i*m)) ≤
      ε * R * ((R^i*m:ℕ):ℝ) := by
  by_contra! h
  have hl (i : ℕ) (hi : i ≤ K) :
      H (R^i*m) ≤ ((R^i*m:ℕ):ℝ) * (C - i * ε) := by
    induction i with
    | zero => simpa using hu m
    | succ i ih =>
      have he := h i (by omega)
      have hg := mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg (α:=ℝ) R)
      rw [pow_succ',mul_assoc]
      push_cast at he hg ⊢
      linarith
  have hn := mul_neg_of_pos_of_neg (by positivity : 0 < ((R^K*m:ℕ):ℝ)) (sub_neg.mpr hK)
  exact (hH _).not_gt ((hl K le_rfl).trans_lt hn)

lemma epLaw.sum_I_scale [Fintype A] [Nonempty A] (hp : p.mass = 1)
    (hz : epPadded W J) (hJ : 0 < J)
    (R : ℕ) {ε : ℝ} {K : ℕ} (hK : Real.log (Fintype.card A) < K * ε)
    {m : ℕ} (hm : 0 < m) :
    ∃ i < K, let n := (R+1)^i*m;
              (∑ t ∈ range J, p.I (epWin W t n) (epWin W (t+n) (R*n))) ≤
                ε * ((R+1:ℕ):ℝ) * n * J := by
  have hh : J * Real.log (Fintype.card A) < (K:ℝ) * (ε*J) := by
    linarith [mul_lt_mul_of_pos_left hK (show (0:ℝ) < J by positivity)]
  have hu (n : ℕ) : p.sumH W J n ≤ n * (J * Real.log (Fintype.card A)) := by
    exact (p.sumH_le W hp J n).trans_eq (by ring)
  obtain ⟨i,hi,he⟩ := ep_scale_search (p.sumH W J) (p.sumH_nn W J)
    hu (Nat.succ_pos R) hh hm
  refine ⟨i,hi,?_⟩
  let n := (R+1)^i*m
  rw [Nat.succ_mul,add_comm (R*n) n,Nat.cast_succ] at he
  refine (p.sum_I_mul W hz R n).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact he.trans_eq (by simp only [Nat.succ_eq_add_one]; ring)

end EPScales

section EPAsyncAPI
open Finset
open scoped Classical
variable {ι : Type*} {A : ι → Type*} {α : Type*} {D e : ℕ}

noncomputable def epRayVal (b : ℕ) (v : α → epV D) {n : ℕ}
    (z : Fin n → α) : epV D := ∑ j : Fin n, (b:ℝ)^j.val • v (z j)

noncomputable def epRayWt {n : ℕ} (w : Fin n → α → ℝ) (z : Fin n → α) : ℝ :=
  ∏ j : Fin n, w j (z j)

def epRayTube (b : ℕ) (v : α → epV D) (W : Set (α → ℝ))
    (P : epV D →L[ℝ] epV e) (f : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∀ w : Fin n → α → ℝ,
  (∀ j, w j ∈ W) → ∀ S : Finset (Fin n → α),
  (∀ x ∈ S, ∀ y ∈ S, ‖P (epRayVal b v x) - P (epRayVal b v y)‖ ≤ 1) →
  ∑ z ∈ S, epRayWt w z ≤ Real.exp (C + (f+ε) * (n * Real.log b))

def epTableFamily (W : ∀ i, Set (A i → ℝ)) : Prop :=
  (∀ i, (W i).Finite) ∧ ∀ i, ∀ w ∈ W i, ∀ a, 0 ≤ w a

variable [Fintype ι]

abbrev epASWord (A : ι → Type*) (n : ι → ℕ) := ∀ i, Fin (n i) → A i

noncomputable def epASVal (b : ι → ℕ) (v : ∀ i, A i → epV D) (q : ι → ℝ)
    {n : ι → ℕ} (z : epASWord A n) : epV D :=
  ∑ i, q i • epRayVal (b i) (v i) (z i)

noncomputable def epASWt {n : ι → ℕ} (w : ∀ i, Fin (n i) → A i → ℝ)
    (z : epASWord A n) : ℝ := ∏ i, epRayWt (w i) (z i)

def epASTubes (b : ι → ℕ) (v : ∀ i, A i → epV D)
    (W : ∀ i, Set (A i → ℝ)) (F : ℝ) : Prop :=
  ∀ e : ℕ, e ≤ D → ∀ P : epV D →L[ℝ] epV e, Function.Surjective P →
  ∃ f : ι → ℝ, (∀ i, epRayTube (b i) (v i) (W i) P (f i)) ∧ (∑ i, f i) - (D-e:ℝ) ≤ F

def epASBound (b : ι → ℕ) (v : ∀ i, A i → epV D)
    (W : ∀ i, Set (A i → ℝ)) (F : ℝ) : Prop :=
  ∀ ε K : ℝ, 0 < ε → 1 ≤ K → ∃ C : ℝ, ∀ L : ℝ, 0 ≤ L →
  ∀ n : ι → ℕ, (∀ i, |n i * Real.log (b i) - L| ≤ K) →
  ∀ q : ι → ℝ, (∀ i, K⁻¹ ≤ |q i| ∧ |q i| ≤ K) →
  ∀ w : ∀ i, Fin (n i) → A i → ℝ, (∀ i j, w i j ∈ W i) →
  ∀ S : Finset (epASWord A n),
  (∀ x ∈ S, ∀ y ∈ S, ‖epASVal b v q x - epASVal b v q y‖ ≤ K) →
  ∑ z ∈ S, epASWt w z ≤ Real.exp (C + (F+ε)*L)

end EPAsyncAPI

section EPLineAPI
open Finset
open scoped Classical
variable {ι : Type*} {A : ι → Type*} {α : Type*} {r b : ℕ}

noncomputable def epScalarVal (b : ℕ) (v : α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ :=
  ∑ j : Fin n, (b:ℝ)^j.val * v (x j)

def epScalarTube (b : ℕ) (v : α → ℝ) (W : Set (α → ℝ)) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∀ w : Fin n → α → ℝ,
  (∀ j, w j ∈ W) → ∀ S : Finset (Fin n → α),
  (∀ x ∈ S, ∀ y ∈ S, |epScalarVal b v x - epScalarVal b v y| ≤ 1) →
  ∑ z ∈ S, epRayWt w z ≤ Real.exp (C + (η+ε) * (n * Real.log b))

noncomputable def epRPValue (c : Fin r → ℕ) (z : Fin r → Fin b) : ℝ :=
  ∑ i, (c i:ℝ) * (z i).val

noncomputable def epRPWeight (w : Fin b → ℝ) (z : Fin r → Fin b) : ℝ :=
  ∏ i, w (z i)

variable [Fintype ι]

def epRPGood (r : ℕ) (b : ι → ℕ) (w : ∀ i, Fin (b i) → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ M : ℕ, 0 < M → ∀ v : Fin r → ℕ,
    ∃ c : Fin r → ℕ, (∀ j, 0 < c j ∧ c j % M = v j % M) ∧
    ∀ i, epScalarTube (b i) (epRPValue c) {epRPWeight (w i)} η

def epLineBound (b : ι → ℕ) (v : ∀ i, A i → ℝ)
    (W : ∀ i, Set (A i → ℝ)) (F : ℝ) : Prop :=
  ∀ ε K : ℝ, 0 < ε → 1 ≤ K → ∃ C : ℝ, ∀ L : ℝ, 0 ≤ L →
  ∀ n : ι → ℕ, (∀ i, |n i * Real.log (b i) - L| ≤ K) →
  ∀ q : ι → ℝ, (∀ i, K⁻¹ ≤ |q i| ∧ |q i| ≤ K) →
  ∀ w : ∀ i, Fin (n i) → A i → ℝ, (∀ i j, w i j ∈ W i) →
  ∀ l : ι, ∀ S : Finset (epASWord A n),
  (∀ x ∈ S, ∀ y ∈ S, ∀ i,
    |q i * (epScalarVal (b i) (v i) (x i) - epScalarVal (b i) (v i) (y i)) -
     q l * (epScalarVal (b l) (v l) (x l) - epScalarVal (b l) (v l) (y l))| ≤ K) →
  ∑ z ∈ S, epASWt w z ≤ Real.exp (C + (F+ε)*L)

def epLineData [∀ i, Fintype (A i)] (b : ι → ℕ) (v : ∀ i, A i → ℝ)
    (W : ∀ i, Set (A i → ℝ)) (ζ η : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ η i ∧ ζ i ≤ 1+η i ∧
    (∀ w ∈ W i, ∑ z, w z ≤ Real.exp (ζ i * Real.log (b i))) ∧
    epScalarTube (b i) (v i) (W i) (η i)

def epLineDigits (b : ι → ℕ) (W : ∀ i, Set (Fin (b i) → ℝ)) (ζ : ι → ℝ) : Prop :=
  ∀ i, ζ i ≤ 1 ∧ ∀ w ∈ W i,
    (∀ a, w a ≤ 1) ∧ ∑ a, w a ≤ Real.exp (ζ i * Real.log (b i))

end EPLineAPI

section EPProjWord
open Finset
open scoped Classical
variable {A Ω : Type*} {D d b : ℕ}

structure epDig (A : Type*) (D : ℕ) where
  w : ℕ → A → ℝ
  nn : ∀ t a, 0 ≤ w t a
  v : ℕ → A → epV D

def epDig.Bounded (E : epDig A D) (K : ℝ) : Prop :=
  (∀ t a, ‖E.v t a‖ ≤ K) ∧ (∀ t a, 0 < E.w t a → |Real.log (E.w t a)| ≤ K)

def epDig.project (E : epDig A D) (P : epV D →L[ℝ] epV d) : epDig A d :=
  ⟨E.w,E.nn,fun t a => P (E.v t a)⟩

noncomputable def epDig.weight (E : epDig A D) (t : ℕ) {n : ℕ} (x : Fin n → A) :=
  ∏ i : Fin n, E.w (t+i.val) (x i)

noncomputable def epDig.out (E : epDig A D) (b t : ℕ) {n : ℕ} (x : Fin n → A) : epV D :=
  ∑ i : Fin n, ((b:ℝ)^i.val)⁻¹ • E.v (t+i.val) (x i)

noncomputable def epDig.image (E : epDig A D) (b : ℕ) (W : ℕ → Ω → A)
    (t n : ℕ) : Ω → epV D := fun i => E.out b t (epWin W t n i)

noncomputable def epDig.cost (E : epDig A D) (W : ℕ → Ω → A) (t n : ℕ) (i : Ω) :=
  -Real.log (E.weight t (epWin W t n i))

def epDig.Valid (E : epDig A D) (p : epLaw Ω) (W : ℕ → Ω → A) (J : ℕ) : Prop :=
  ∀ i, 0 < p.w i → ∀ t, t < J → 0 < E.w t (W t i)

lemma epDig.project_bounded (E : epDig A D) (P : epV D →L[ℝ] epV d)
    {K K' : ℝ} (he : E.Bounded K) (hk : K ≤ K') (hk' : ‖P‖ * K ≤ K') :
    (E.project P).Bounded K' :=
  ⟨fun t a => (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (he.1 t a)
     (norm_nonneg _)).trans hk'),fun t a h => (he.2 t a h).trans hk⟩

lemma epDig.project_weight (E : epDig A D) (P : epV D →L[ℝ] epV d)
    (t : ℕ) {n : ℕ} (x : Fin n → A) :
    (E.project P).weight t x = E.weight t x := rfl

lemma epDig.project_out (E : epDig A D) (P : epV D →L[ℝ] epV d)
    (b t : ℕ) {n : ℕ} (x : Fin n → A) :
    (E.project P).out b t x = P (E.out b t x) := by
  simp only [out,project,map_sum,map_smul]

lemma epDig.weight_nn (E : epDig A D) (t : ℕ) {n : ℕ} (x : Fin n → A) :
    0 ≤ E.weight t x := prod_nonneg (fun _ _ => E.nn _ _)

lemma epDig.weight_pos_iff (E : epDig A D) (t : ℕ) {n : ℕ} (x : Fin n → A) :
    0 < E.weight t x ↔ ∀ i : Fin n, 0 < E.w (t+i.val) (x i) := by
  constructor
  · intro h i
    exact (E.nn _ _).lt_of_ne (fun he => h.ne' (prod_eq_zero (mem_univ i) he.symm))
  · intro h
    exact prod_pos fun i _ => h i

lemma epDig.weight_bound (E : epDig A D) {K : ℝ} (he : E.Bounded K)
    (t : ℕ) {n : ℕ} (x : Fin n → A) : E.weight t x ≤ Real.exp (n*K) := by
  have hh (i : Fin n) : E.w (t+i.val) (x i) ≤ Real.exp K := by
    rcases (E.nn (t+i.val) (x i)).eq_or_lt with hz|hp
    · exact hz.symm.le.trans (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp hp).mp (le_of_abs_le (he.2 _ _ hp))
  have hg := prod_le_prod₀ (s:=univ) (fun i _ => E.nn (t+i.val) (x i)) (fun i _ => hh i)
  simpa only [weight,← Real.exp_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hg

lemma epDig.log_weight_bound (E : epDig A D) {K : ℝ} (he : E.Bounded K)
    (t : ℕ) {n : ℕ} (x : Fin n → A) (hx : 0 < E.weight t x) :
    |Real.log (E.weight t x)| ≤ n*K := by
  rw [weight_pos_iff] at hx
  rw [weight,Real.log_prod (fun i _ => (hx i).ne')]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => he.2 _ _ (hx i)))

lemma epDig.out_bound (E : epDig A D) {K : ℝ} (hk : 0 ≤ K) (he : E.Bounded K)
    (hb : 1 < b) (t : ℕ) {n : ℕ} (x : Fin n → A) : ‖E.out b t x‖ ≤ 2*K := by
  have hh (i : Fin n) : ‖((b:ℝ)^i.val)⁻¹ • E.v (t+i.val) (x i)‖ ≤
      (1/2:ℝ)^i.val * K := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((b:ℝ)^i.val)⁻¹),← inv_pow]
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hbi : (b:ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hb'
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbi _) (he.1 _ _) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hh i)).trans ?_)
  rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j)]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le n) hk

lemma epDig.out_diff (E : epDig A D) {K : ℝ} (hk : 0 ≤ K) (he : E.Bounded K)
    (hb : 1 < b) (t : ℕ) {n : ℕ} (x y : Fin n → A) :
    ‖E.out b t x - E.out b t y‖ ≤ 4*K := by
  exact (norm_sub_le _ _).trans (by linarith [E.out_bound hk he hb t x,E.out_bound hk he hb t y])

lemma epDig.weight_add (E : epDig A D) (t n m : ℕ) (x : Fin (n+m) → A) :
    E.weight t x =
    E.weight t (fun j : Fin n => x (Fin.castAdd m j)) *
      E.weight (t+n) (fun j : Fin m => x (Fin.natAdd n j)) := by
  unfold weight
  rw [Fin.prod_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_assoc]

lemma epDig.out_add (E : epDig A D) (b t n m : ℕ) (x : Fin (n+m) → A) :
    E.out b t x =
    E.out b t (fun j : Fin n => x (Fin.castAdd m j)) +
      ((b:ℝ)^n)⁻¹ • E.out b (t+n) (fun j : Fin m => x (Fin.natAdd n j)) := by
  unfold out
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_assoc,pow_add,mul_inv,smul_sum,mul_smul]

lemma epDig.image_add (E : epDig A D) (b : ℕ) (W : ℕ → Ω → A) (t n m : ℕ) (i : Ω) :
    E.image b W t (n+m) i =
    E.image b W t n i + ((b:ℝ)^n)⁻¹ • E.image b W (t+n) m i := by
  unfold image
  rw [out_add]
  unfold epWin
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_assoc]

lemma epDig.valid_win (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {J t n : ℕ}
    (hv : E.Valid p W J) (ht : t+n ≤ J) {i : Ω} (hi : 0 < p.w i) :
    0 < E.weight t (epWin W t n i) := by
  rw [weight_pos_iff]
  exact fun j => hv i hi (t+j.val) (by omega)

lemma epDig.win_weight (E : epDig A D) (W : ℕ → Ω → A) (t n m : ℕ) (i : Ω) :
    E.weight t (epWin W t (n+m) i) =
    E.weight t (epWin W t n i) * E.weight (t+n) (epWin W (t+n) m i) := by
  rw [weight_add]
  unfold epWin
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_assoc]

variable [Fintype Ω]

noncomputable def epDig.C (E : epDig A D) (p : epLaw Ω) (W : ℕ → Ω → A) (t n : ℕ) :=
  p.E (E.cost W t n)

lemma epDig.C_add (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {J : ℕ}
    (hv : E.Valid p W J) (t n m : ℕ) (ht : t+(n+m) ≤ J) :
    E.C p W t (n+m) = E.C p W t n + E.C p W (t+n) m := by
  unfold C
  rw [← p.E_add]
  apply p.E_congr
  intro i hi
  unfold cost
  rw [win_weight,Real.log_mul (E.valid_win hv (by omega) hi).ne'
    (E.valid_win hv (by omega) hi).ne']
  ring

lemma epDig.C_abs (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {J : ℕ} {K : ℝ}
    (hp : p.mass = 1) (he : E.Bounded K) (hv : E.Valid p W J) (t n : ℕ) (ht : t+n ≤ J) :
    |E.C p W t n| ≤ n*K := by
  rw [C,← one_mul (n*K),← hp]
  apply p.abs_E_le
  intro i hi
  rw [cost,abs_neg]
  exact E.log_weight_bound he _ _ (E.valid_win hv ht hi)

end EPProjWord

section EPProjCost
open Finset
open scoped Classical
variable {A B Ω : Type*} {D d b : ℕ}

def epDig.Small (E : epDig A D) (b t l : ℕ) (R : ℝ) {n : ℕ} (S : Finset (Fin n → A)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (b:ℝ)^l * ‖E.out b t x - E.out b t y‖ ≤ R

def epDig.Cap (E : epDig A D) (b t n l : ℕ) (R s : ℝ) : Prop :=
  ∀ S : Finset (Fin n → A), E.Small b t l R S → ∑ x ∈ S, E.weight t x ≤ Real.exp (-s)

lemma epDig.Cap.mono {E : epDig A D} {t n l : ℕ} {R R' s s' : ℝ}
    (h : E.Cap b t n l R s) (hR : R' ≤ R) (hs : s' ≤ s) : E.Cap b t n l R' s' := by
  intro S hh
  refine (h S ?_).trans (Real.exp_le_exp.mpr (neg_le_neg hs))
  exact fun x hx y hy => (hh _ hx _ hy).trans hR

lemma epDig.cap_baseline [Fintype A] [Nonempty A] (E : epDig A D) {K : ℝ} (he : E.Bounded K)
    (b t n l : ℕ) (R : ℝ) : E.Cap b t n l R (-n * (K + Real.log (Fintype.card A))) := by
  intro S _
  have h := sum_le_sum (s:=S) (fun x _ => E.weight_bound he t x)
  rw [sum_const,nsmul_eq_mul] at h
  have hc : (S.card:ℝ) ≤ (Fintype.card A : ℝ)^n := by
    have hu := card_le_univ S
    rw [Fintype.card_fun,Fintype.card_fin] at hu
    exact_mod_cast hu
  refine (h.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)).trans_eq ?_
  rw [show -(- (n:ℝ) * (K + Real.log (Fintype.card A))) =
      n*Real.log (Fintype.card A)+n*K by ring,Real.exp_add,
      ← Real.log_pow,Real.exp_log (by positivity)]

lemma ep_sm_scaled_sub (hb : 0 < b) (n k : ℕ) (z x y : epV d) :
    (b:ℝ)^(n+k) * ‖(z + ((b:ℝ)^n)⁻¹ • x) - (z + ((b:ℝ)^n)⁻¹ • y)‖ =
    (b:ℝ)^k * ‖x-y‖ := by
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((b:ℝ)^n)⁻¹),pow_add]
  field_simp

lemma epDig.image_scaled (E : epDig A D) (hb : 0 < b) (W : ℕ → Ω → A)
    (t n k l : ℕ) {i j : Ω} (h : epWin W t n i = epWin W t n j) :
    (b:ℝ)^(n+l) * ‖E.image b W t (n+k) i - E.image b W t (n+k) j‖ =
      (b:ℝ)^l * ‖E.image b W (t+n) k i - E.image b W (t+n) k j‖ := by
  have he : E.image b W t n i = E.image b W t n j := congrArg (E.out b t) h
  rw [image_add,image_add,he,ep_sm_scaled_sub hb]

lemma epDig.image_scaled_prefix (E : epDig A D) (hb : 0 < b)
    (W : ℕ → Ω → A) (t n k : ℕ) {i j : Ω} (h : epWin W t n i = epWin W t n j) :
    (b:ℝ)^n * ‖E.image b W t (n+k) i - E.image b W t (n+k) j‖ =
      ‖E.image b W (t+n) k i - E.image b W (t+n) k j‖ := by
  simpa only [Nat.add_zero,pow_zero,one_mul] using E.image_scaled hb W t n k 0 h

variable [Fintype Ω]

lemma epDig.cap_entropy (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A}
    {J : ℕ} (hv : E.Valid p W J) {t n l : ℕ} (ht : t+n ≤ J) {R s : ℝ}
    (hc : E.Cap b t n l R s)
    (X : Ω → B)
    (hd : ∀ i j, 0 < p.w i → 0 < p.w j → X i = X j →
      (b:ℝ)^l * ‖E.image b W t n i - E.image b W t n j‖ ≤ R) :
    p.Hc (epWin W t n) X ≤ E.C p W t n - p.mass*s := by
  have hp (x : B) (_ : x ∈ p.vals X) (w : Fin n → A)
      (hw : w ∈ (p.slice X x).vals (epWin W t n)) :
      0 < E.weight t w := by
    obtain ⟨i,hi,rfl⟩ := (p.slice X x).mem_vals.mp hw
    exact E.valid_win hv ht ((p.slice_pos X x i).mp hi).2
  have hs (x : B) (_ : x ∈ p.vals X) :
      ∑ w ∈ (p.slice X x).vals (epWin W t n), E.weight t w ≤ Real.exp (-s) := by
    apply hc
    intro w hw z hz
    obtain ⟨i,hi,rfl⟩ := (p.slice X x).mem_vals.mp hw
    obtain ⟨j,hj,rfl⟩ := (p.slice X x).mem_vals.mp hz
    rw [epLaw.slice_pos] at hi hj
    exact hd i j hi.2 hj.2 (hi.1.trans hj.1.symm)
  refine (p.Hc_le_cost (epWin W t n) X (fun _ => E.weight t) (fun _ => Real.exp (-s))
    (fun _ _ => Real.exp_pos _) hp hs).trans_eq ?_
  rw [C,← p.E_const, ← p.E_sub]
  apply p.E_congr
  intro i _
  rw [cost,Real.log_exp]
  ring

lemma epDig.cell_lower (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A}
    {J : ℕ} (hv : E.Valid p W J) {t n l : ℕ} (ht : t+n ≤ J) {R s : ℝ}
    (hc : E.Cap b t n l R s) (hr : 1 ≤ R) :
    p.winH W t n - E.C p W t n + p.mass*s ≤ p.H (epCell b l ∘ E.image b W t n) := by
  let X := epCell b l ∘ E.image b W t n
  have hd (i j : Ω) (_ : 0 < p.w i) (_ : 0 < p.w j) (e : X i = X j) :
      (b:ℝ)^l * ‖E.image b W t n i - E.image b W t n j‖ ≤ R :=
    (epCell_close e).le.trans hr
  have he := E.cap_entropy hv ht hc X hd
  have hh := p.H_le_add_Hc (epWin W t n) X
  unfold epLaw.winH
  change _ ≤ p.H X
  linarith

end EPProjCost
