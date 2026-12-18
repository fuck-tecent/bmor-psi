import Mathlib

/- Simultaneous approximation and the sampling maps adapt ideas from our
IR1 proof. A second displacement tests an affine slope, including slopes
as large as a constant times the number of mesh points. -/
open Real Filter Finset MeasureTheory
namespace LocalWaves
noncomputable section
def e (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))
def τ (X k : ℕ) := log ((k:ℝ)/X)
def phase (X : ℕ) (w : ℝ) (k : ℕ) := w * log ((k:ℝ)/X)
def cost (X : ℕ) (w σ b : ℝ) (k : ℕ) := ‖e (sin (phase X w k)) - e (b+σ*τ X k)‖^2
def L := log (5/4:ℝ)
def R (X : ℕ) := Finset.Icc X (5*X/4)
def H (j : ℕ) := log (1+1/(j:ℝ))

lemma approx (N Q : ℕ) (freq : Fin N → ℝ) (hQ : 0 < Q) :
    ∃ w : ℝ, 1000 ≤ w ∧ w ≤ 8000 * (Q:ℝ)^N ∧
    ∀ p : Fin N, ∃ z : ℤ, |w * freq p - 2 * π * z| ≤ 8000 / Q := by
  let P := Fin N
  let size := Q ^ N
  let t := fun (i : Fin (size+1)) (p : Fin N) => 1000 * (i.val : ℝ) * freq p
  let box := fun (i : Fin (size+1)) (p : P) =>
    ⌊(Q:ℝ) * Int.fract (t i p)⌋₊
  have hq : (0:ℝ) < Q := by positivity
  have inside (i : Fin (size+1)) (p : P) : box i p < Q := by
    apply (Nat.floor_lt (mul_nonneg hq.le (Int.fract_nonneg _))).mpr
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (t i p)) hq
  let b : Fin (size+1) → P → Fin Q := fun i p => ⟨box i p, inside i p⟩
  have hcard : Fintype.card (P → Fin Q) < Fintype.card (Fin (size+1)) := by
    simp [P, size]
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt b hcard
  have hpair : ∃ i j : Fin (size+1), j < i ∧ b i = b j := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨j,i,h,he.symm⟩
    · exact ⟨i,j,h,he⟩
  obtain ⟨r,s,hrs,hb⟩ := hpair
  let d := (r.val:ℝ) - s.val
  have hlo : 1 ≤ d := by
    have h : (s.val:ℝ) + 1 ≤ r.val := by exact_mod_cast (show s.val+1 ≤ r.val from hrs)
    dsimp [d]; linarith
  have hhi : d ≤ (Q:ℝ)^N := by
    have h : (r.val:ℝ) ≤ (Q:ℝ)^N := by
      exact_mod_cast (show r.val ≤ size from Nat.le_of_lt_succ r.isLt)
    dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) s.val]
  refine ⟨2*π*1000*d, ?_, ?_, ?_⟩
  · nlinarith [Real.pi_gt_three]
  · nlinarith [Real.pi_lt_four]
  intro p
  refine ⟨⌊t r p⌋ - ⌊t s p⌋, ?_⟩
  have eq : ⌊(Q:ℝ)*Int.fract (t r p)⌋₊ = ⌊(Q:ℝ)*Int.fract (t s p)⌋₊ :=
    congrArg Fin.val (congrFun hb p)
  have hr := Nat.floor_le (mul_nonneg hq.le (Int.fract_nonneg (t r p)))
  have hs := Nat.floor_le (mul_nonneg hq.le (Int.fract_nonneg (t s p)))
  have hr' := Nat.lt_floor_add_one ((Q:ℝ)*Int.fract (t r p))
  have hs' := Nat.lt_floor_add_one ((Q:ℝ)*Int.fract (t s p))
  rw [eq] at hr hr'
  have hsmall : |Int.fract (t r p) - Int.fract (t s p)| ≤ 1 / (Q:ℝ) := by
    rw [abs_le, ← neg_div, div_le_iff₀ hq, le_div_iff₀ hq]
    constructor <;> linarith
  have hh : 2*π*1000*d * freq p - 2*π*((⌊t r p⌋ - ⌊t s p⌋ : ℤ) : ℝ) =
      2*π*(Int.fract (t r p) - Int.fract (t s p)) := by
    rw [Int.cast_sub]
    unfold Int.fract t d
    ring
  rw [hh, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
  calc
    _ ≤ 8000 * (1/(Q:ℝ)) := mul_le_mul (by linarith [Real.pi_lt_four]) hsmall
      (abs_nonneg _) (by norm_num)
    _ = _ := by ring

def shift (w t : ℝ) (k : ℕ) := ⌈(k:ℝ)*Real.exp (t/w)⌉₊

lemma shift_mono {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) : StrictMono (shift w t) := by
  have h : 1 ≤ Real.exp (t/w) := Real.one_le_exp_iff.mpr (by positivity)
  intro i j hij
  apply Nat.lt_ceil.mpr
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ (i:ℝ)*Real.exp (t/w) by positivity)
  have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  unfold shift
  nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (t/w)).le]

lemma shift_mem {X k : ℕ} {w t : ℝ} (hX : 100 ≤ X) (hw : 1000 ≤ w)
    (ht : 0 ≤ t) (ht' : t ≤ 8) (hk : k ∈ Finset.Icc X (11*X/10)) :
    shift w t k ∈ Finset.Icc X (123*X/100) := by
  have hw' : 0 < w := by linarith
  have ht1 : t/w ≤ 1/100 := (div_le_iff₀ hw').mpr (by linarith)
  have h : 1 ≤ Real.exp (t/w) := Real.one_le_exp_iff.mpr (by positivity)
  have hi : Real.exp (t/w) ≤ 11/10 :=
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-t/w)).mpr (by linarith))
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
  have h3 : (100:ℝ) ≤ X := by exact_mod_cast hX
  have h4 : 10*(k:ℝ) ≤ 11*X := by exact_mod_cast (show 10*k ≤ 11*X by omega)
  have hlo : (k:ℝ) ≤ (shift w t k:ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans (Nat.le_ceil _)
  have hup : (shift w t k:ℝ) < (k:ℝ)*Real.exp (t/w) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : 100*(shift w t k:ℝ) ≤ 123*X := by
    linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) k)]
  have h6 : 100*shift w t k ≤ 123*X := by exact_mod_cast h5
  exact Finset.mem_Icc.mpr ⟨h1.trans (by exact_mod_cast hlo), by omega⟩

lemma shift_error {X k : ℕ} {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) (hX : 100*w ≤ X)
    (hk : X ≤ k) : |phase X w (shift w t k) - (phase X w k + t)| ≤ w/X := by
  have hxp : (0:ℝ) < X := by linarith
  have hk' : (X:ℝ) ≤ k := by exact_mod_cast hk
  have hkp := lt_of_lt_of_le hxp hk'
  let a := (k:ℝ)*Real.exp (t/w)
  let j := shift w t k
  have hka : (k:ℝ) ≤ a := le_mul_of_one_le_right hkp.le (Real.one_le_exp_iff.mpr (by positivity))
  have ha := lt_of_lt_of_le hkp hka
  have hj : a ≤ j := Nat.le_ceil _
  have hjp := lt_of_lt_of_le ha hj
  have hh : (j:ℝ) < a+1 := Nat.ceil_lt_add_one ha.le
  have he : phase X w j - (phase X w k + t) = w * log ((j:ℝ)/a) := by
    unfold phase a
    rw [log_div hjp.ne' hxp.ne', log_div hkp.ne' hxp.ne',
      log_div hjp.ne' (by positivity), log_mul hkp.ne' (by positivity), log_exp]
    field_simp
    ring
  change |phase X w j - _| ≤ _
  rw [he, abs_of_nonneg (mul_nonneg hw.le (Real.log_nonneg ((one_le_div ha).mpr hj)))]
  calc
    _ ≤ w * ((j:ℝ)/a - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hw.le
    _ ≤ w * (1/a) := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      rw [sub_le_iff_le_add, div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
      linarith
    _ ≤ w/X := by
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left hw.le hxp (hk'.trans hka)

lemma e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
lemma e_add (s t : ℝ) : e (s+t) = e s * e t := by simp [e, mul_add, Complex.exp_add]
lemma e_zero : e 0 = 1 := by simp [e]

lemma choose_wave {η : ℝ} (hη : 0 < η) :
    ∃ w : ℝ, 1000 ≤ w ∧ ∀ j : ℕ, 8 ≤ j → ∀ u : ℝ,
      ‖e (sin (w*(u+H j)) - sin (w*u)) - 1‖^2 ≤ η*j := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / η)
  obtain ⟨Q,hQ⟩ := exists_nat_gt (8000 / √η)
  have hp : (0:ℝ) < Q := lt_trans (by positivity) hQ
  obtain ⟨w, hw, _, h⟩ := approx N Q (fun i => H i.val) (by exact_mod_cast hp)
  refine ⟨w,hw,?_⟩
  intro j hj u
  by_cases hsmall : j < N
  · obtain ⟨z,hz⟩ := h ⟨j,hsmall⟩
    have h1 : |w * H j - 2*π*z| ≤ √η := hz.trans
      ((div_le_iff₀ hp).mpr (by linarith [(div_lt_iff₀ (by positivity : 0 < √η)).mp hQ]))
    have h2 := Real.abs_sin_sub_sin_le (w*(u+H j)) (w*u+z*(2*π))
    rw [sin_add_int_mul_two_pi, show w*(u+H j) - (w*u+z*(2*π)) = w*H j-2*π*z by ring] at h2
    have h3 : ‖e (sin (w*(u+H j)) - sin (w*u)) - 1‖ ≤ √η := by
      apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
      rw [Real.norm_eq_abs]
      exact h2.trans h1
    have hh := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [sq_sqrt hη.le] at hh
    exact hh.trans (le_mul_of_one_le_right hη.le (by exact_mod_cast (show 1 ≤ j by omega)))
  · have he (x : ℝ) : ‖e x - 1‖ ≤ 2 := by
      have h' := norm_sub_le (e x) 1
      rw [e_norm,norm_one] at h'
      linarith
    have hn : 4/η < j := hN.trans_le (by exact_mod_cast (show N ≤ j by omega))
    exact (pow_le_pow_left₀ (norm_nonneg _) (he _) 2).trans
      (by linarith [(div_lt_iff₀ hη).mp hn])

lemma aggregate {w η : ℝ} (hη : 0 < η) {X j : ℕ} (hj2 : (j:ℝ)^2 ≤ X) (hj : 8 ≤ j)
    (hb : ∀ u : ℝ, ‖e (sin (w*(u+H j)) - sin (w*u)) - 1‖^2 ≤ η*j) :
    let g := fun u : ℝ => ‖e (sin (w*(u+H j)) - sin (w*u)) - 1‖^2
    (∫ u in Set.Icc 0 (L-H j), g u) ≤ η*j ∧
    (∑ m ∈ (Finset.range (X+1)).filter (fun m => j*m ∈ R X ∧ (j+1)*m ∈ R X),
      g (τ X (j*m))) ≤ η*X := by
  intro g
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  have hJ : 0 ≤ H j := log_nonneg (by simp)
  have hu : H j ≤ L := log_le_log (by positivity)
    (show 1+1/(j:ℝ) ≤ 5/4 from by field_simp; linarith)
  have hL : L ≤ 1 := by
    unfold L
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  constructor
  · have hc : Continuous g := by unfold g e; fun_prop
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : 0 ≤ L-H j)]
    have he : (∫ u in (0:ℝ)..L-H j, g u) ≤ ∫ _u in (0:ℝ)..L-H j, η*j :=
      intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun u _ => hb u)
    rw [intervalIntegral.integral_const, smul_eq_mul] at he
    exact he.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  · let I := (Finset.range (X+1)).filter (fun m => j*m ∈ R X ∧ (j+1)*m ∈ R X)
    have sub : I ⊆ Finset.Icc (X/j) ((5*X/4)/j) := by
      intro m hm
      obtain ⟨_,h1,_⟩ := Finset.mem_filter.mp hm
      obtain ⟨h2,h3⟩ := Finset.mem_Icc.mp h1
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_of_le_mul h2,
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h3)⟩
    have hc : I.card*j ≤ X := by
      by_cases hem : I.Nonempty
      · obtain ⟨m,hm⟩ := hem
        obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hm
        obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp h1
        obtain ⟨_,hhi'⟩ := Finset.mem_Icc.mp h2
        have hjj : j^2 ≤ X := by exact_mod_cast hj2
        have hcard := Finset.card_le_card sub
        rw [Nat.card_Icc] at hcard
        obtain ⟨h5,h6⟩ := Finset.mem_Icc.mp (sub hm)
        have hh := Nat.mul_le_mul_right j (show I.card + X/j ≤ 5*X/4/j + 1 by omega)
        rw [add_mul,add_mul,one_mul] at hh
        have h7 := Nat.div_mul_le_self (5*X/4) j
        have h8 := Nat.lt_div_mul_add (a := X) (by omega : 0 < j)
        have h9 : 8*j ≤ X := by
          nlinarith
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty, zero_mul]; omega
    have h : (∑ m ∈ I, g (τ X (j*m))) ≤ ∑ _m ∈ I, η*j :=
      Finset.sum_le_sum fun m _ => hb _
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hc' : (I.card:ℝ)*j ≤ X := by exact_mod_cast hc
    exact h.trans (by linarith [mul_le_mul_of_nonneg_left hc' hη.le])


lemma chord (x y : ℝ) : ‖e x - e y‖ = |2*sin ((x-y)/2)| := by
  have he : e x - e y = (e (x-y)-1) * e y := by
    rw [sub_mul,← e_add, sub_add_cancel,one_mul]
  rw [he,norm_mul,e_norm,mul_one,e,Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

lemma chord_le (x y : ℝ) : ‖e x - e y‖ ≤ |x-y| := by
  have he : e x - e y = (e (x-y)-1) * e y := by
    rw [sub_mul,← e_add, sub_add_cancel,one_mul]
  rw [he,norm_mul,e_norm,mul_one,e,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma chord_lower {x y : ℝ} (h : |x-y| ≤ 9/2) : |x-y| ≤ 10 * ‖e x - e y‖ := by
  have aux : ∀ u : ℝ, |u| ≤ 9/4 → |u| ≤ 10 * |sin u| := by
    intro u hu
    have h1 : sin |u| ≤ |sin u| := by
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]; exact le_abs_self _
      · rw [abs_of_nonpos h,sin_neg]; exact neg_le_abs _
    have h2 : |u|^3 ≤ |u| *(9/4)^2 := by
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2) (abs_nonneg _)
    linarith [Real.sin_ge_sub_cube (abs_nonneg u),abs_nonneg u]
  have h3 := aux ((x-y)/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  rw [chord, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
  linarith

lemma chord_tri (x y z : ℝ) : ‖e x-e z‖ ≤ ‖e x-e y‖ + ‖e y-e z‖ := by
  simpa only [dist_eq_norm] using dist_triangle (e x) (e y) (e z)

lemma product_error (x y u v : ℝ) :
    ‖e (x+y) - e (u+v)‖ ≤ ‖e x-e u‖ + ‖e y-e v‖ := by
  apply (chord_tri _ (u+y) _).trans
  rw [e_add,e_add,e_add,← sub_mul,← mul_sub,norm_mul,norm_mul,e_norm,e_norm,one_mul,mul_one]

lemma forbid_three {x y u t : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha : ‖e x - e (u+0*t)‖ ≤ 1/40)
    (hb : ‖e y - e (u+(π/2)*t)‖ ≤ 1/40)
    (hc : ‖e (-x) - e (u+π*t)‖ ≤ 1/40)
    (hd : ‖e (-y) - e (u+(π/2+π)*t)‖ ≤ 1/40)
    (he : x^2 + y^2 = 1) : False := by
  have h1 := (product_error _ _ _ _).trans (add_le_add ha hc)
  have h2 := (product_error _ _ _ _).trans (add_le_add hb hb)
  have h3 := (product_error _ _ _ _).trans (add_le_add hb hd)
  have h4 := (product_error _ _ _ _).trans (add_le_add hc hc)
  rw [show u+0*t+(u+π*t) = u+π/2*t+(u+π/2*t) by ring,norm_sub_rev] at h1
  rw [show u+π/2*t+(u+(π/2+π)*t) = u+π*t+(u+π*t) by ring,norm_sub_rev] at h3
  have h5 := (chord_tri _ _ _).trans (add_le_add h2 h1)
  have h6 := (chord_tri _ _ _).trans (add_le_add h4 h3)
  rw [add_neg_cancel] at h5 h6
  have hp (r : ℝ) (hr : |r| ≤ 1) (hh : ‖e (r+r)-e 0‖ ≤ 1/40+1/40+(1/40+1/40)) :
      r^2 ≤ 1/4 := by
    have hl := chord_lower (x := r+r) (y := 0)
      (by rw [sub_zero,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
    rw [abs_le] at hl
    nlinarith [hl.1,hl.2]
  have h7 := hp y hy h5
  have h8 := hp (-x) (by rwa [abs_neg]) h6
  nlinarith

lemma slope {X k : ℕ} {w σ b : ℝ} (hw : 1000 ≤ w) (hx : 10000*w ≤ X)
    (hk : k ∈ Finset.Icc X (11*X/10)) (hs : |σ-w| ≤ 4*X)
    (ha : cost X w σ b k ≤ 1/100000000)
    (hb : cost X w σ b (k+1) ≤ 1/100000000) : |σ| ≤ (X:ℝ)/100 := by
  have hp : (0:ℝ) < X := by linarith
  obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
  have hk' : (X:ℝ) ≤ k := by exact_mod_cast hk1
  have hk'' : 10*(k:ℝ) ≤ 11*X := by exact_mod_cast (show 10*k ≤ 11*X by omega)
  have hkp := hp.trans_le hk'
  have hΔ : τ X (k+1) - τ X k = log ((k+1:ℕ):ℝ) - log k := by
    unfold τ
    rw [log_div (by positivity) hp.ne',log_div hkp.ne' hp.ne']
    ring
  let d := τ X (k+1) - τ X k
  have dlo : (1:ℝ)/(2*X) ≤ d := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)/(k+1:ℕ))
    rw [log_div (by positivity) (by positivity)] at h
    unfold d
    rw [hΔ]
    refine le_trans (b := 1-(k:ℝ)/(k+1:ℕ)) ?_ (by linarith)
    push_cast
    field_simp
    linarith
  have dhi : d ≤ (1:ℝ)/X := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k+1:ℕ):ℝ)/k)
    rw [log_div (by positivity) (by positivity)] at h
    unfold d
    rw [hΔ]
    apply h.trans
    push_cast
    field_simp
    linarith
  have hd : 0 ≤ d := le_trans (by positivity) dlo
  let F := fun j : ℕ => sin (phase X w j)
  let G := fun j : ℕ => b+σ*τ X j
  have hi : |G (k+1)-G k| = |σ| *d := by
    unfold G
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hd]
  have hs' : |σ| ≤ 4*X+w := by
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  have hup : |G (k+1)-G k| ≤ 9/2 := by
    rw [hi]
    apply (mul_le_mul hs' dhi hd (by linarith)).trans
    field_simp
    linarith
  have hj : ‖e (F (k+1))-e (F k)‖ ≤ 1/10000 := by
    apply (chord_le _ _).trans
    apply (abs_sin_sub_sin_le _ _).trans
    change |w*τ X (k+1)-w*τ X k| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg hd,abs_of_pos (by linarith : 0<w)]
    apply (mul_le_mul_of_nonneg_left dhi (by linarith : 0 ≤ w)).trans
    field_simp
    linarith
  have ha' : ‖e (F k)-e (G k)‖ ≤ 1/10000 := by
    change ‖e (F k)-e (G k)‖^2 ≤ _ at ha
    nlinarith
  have hb' : ‖e (G (k+1))-e (F (k+1))‖ ≤ 1/10000 := by
    change ‖e (F (k+1))-e (G (k+1))‖^2 ≤ _ at hb
    rw [norm_sub_rev]; nlinarith
  have ht := (chord_tri _ _ _).trans (add_le_add hb' ((chord_tri _ _ _).trans (add_le_add hj ha')))
  have he := chord_lower hup
  rw [hi] at he
  have hl : |σ| *(1/(2*X:ℝ)) ≤ 3/1000 := by
    linarith [mul_le_mul_of_nonneg_left dlo (abs_nonneg σ)]
  field_simp at hl
  linarith



lemma near {X k : ℕ} {w σ b t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) (hX : 10000*w ≤ X)
    (hx : 100 ≤ X) (hk : X ≤ k) (hs : |σ| ≤ (X:ℝ)/100)
    (hc : cost X w σ b (shift w t k) ≤ 1/100000000) :
    ‖e (sin (phase X w k + t)) - e ((b+σ*τ X k) + t*(σ/w))‖ ≤ 1/40 := by
  let j := shift w t k
  have hp : (0:ℝ) < X := by linarith
  have h : ‖e (sin (phase X w j)) - e (b+σ*τ X j)‖ ≤ 1/10000 := by
    change ‖e (sin (phase X w j)) - e (b+σ*τ X j)‖^2 ≤ 1/100000000 at hc
    nlinarith
  have hl : ‖e (sin (phase X w k + t)) - e (sin (phase X w j))‖ ≤ 1/10000 := by
    rw [norm_sub_rev]
    apply (chord_le _ _).trans
    apply (abs_sin_sub_sin_le _ _).trans
    apply (shift_error hw ht (by linarith) hk).trans
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hr : ‖e (b+σ*τ X j) - e ((b+σ*τ X k) + t*(σ/w))‖ ≤ 1/100 := by
    apply (chord_le _ _).trans
    rw [show b+σ*τ X j - ((b+σ*τ X k) + t*(σ/w)) = σ * (τ X j-(τ X k + t/w)) by ring,
      abs_mul]
    have he := shift_error (w := 1) (t := t/w) (by norm_num) (by positivity)
      (by norm_num; exact_mod_cast hx : 100*(1:ℝ) ≤ X) hk
    simp only [phase,one_mul,shift,div_one] at he
    exact (mul_le_mul hs he (abs_nonneg _) (by positivity)).trans (by field_simp; norm_num)
  exact (chord_tri _ _ _).trans ((add_le_add hl ((chord_tri _ _ _).trans (add_le_add h hr))).trans
    (by norm_num))

lemma oscillation {X : ℕ} {w σ : ℝ} (hX : 100 ≤ X) (hw : 1000 ≤ w)
    (hx : 10000*w ≤ X) (hs : |σ-w| ≤ 4*X) (b : ℝ) :
    (1/5000000000:ℝ)*X ≤ ∑ k ∈ R X, cost X w σ b k := by
  let I := Finset.Icc X (11*X/10)
  let F := fun t k => cost X w σ b (shift w t k)
  let A := fun k => cost X w σ b (k+1)
  let T := ∑ k ∈ R X, cost X w σ b k
  have hw' : 0 < w := by linarith
  have adj : (∑ k ∈ I, A k) ≤ T := by
    apply Finset.sum_le_sum_of_injOn (fun k => k+1) (by intro i hi j hj he; dsimp at he; omega)
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i _
      exact le_rfl
    · intro i _ _
      exact sq_nonneg _
  have small (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 8) : (∑ k ∈ I, F t k) ≤ T := by
    apply Finset.sum_le_sum_of_injOn (shift w t) (shift_mono hw' ht).injective.injOn
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (shift_mem hX hw ht ht' hk)
      exact Finset.mem_Icc.mpr ⟨h1,by omega⟩
    · intro i _
      exact le_rfl
    · intro i _ _
      exact sq_nonneg _
  have lower (k : ℕ) (hk : k ∈ I) :
      (1/100000000:ℝ) ≤ F 0 k + F π k + F (π/2) k + F (π/2+π) k + A k := by
    by_contra! h
    have hh (t : ℝ) : 0 ≤ F t k := sq_nonneg _
    have h0 := hh 0
    have h1 := hh π
    have h2 := hh (π/2)
    have h3 := hh (π/2+π)
    have h4 : 0 ≤ A k := sq_nonneg _
    have h5 : F 0 k ≤ 1/100000000 := by linarith
    have h6 : A k ≤ 1/100000000 := by linarith
    have hσ := slope hw hx hk hs (b := b) (by simpa [F,shift] using h5) h6
    have aux (t : ℝ) (ht : 0 ≤ t) (hc : F t k ≤ 1/100000000) :=
      near (b := b) hw' ht hx hX (Finset.mem_Icc.mp hk).1 hσ hc
    have u := aux 0 le_rfl h5
    have v := aux π pi_pos.le (by linarith)
    have s := aux (π/2) (by positivity) (by linarith)
    have z := aux (π/2+π) (by positivity) (by linarith)
    rw [add_zero] at u
    rw [sin_add_pi] at v
    rw [sin_add_pi_div_two] at s
    rw [← add_assoc (phase X w k), sin_add_pi, sin_add_pi_div_two] at z
    exact forbid_three (abs_sin_le_one _) (abs_cos_le_one _) u s v z (sin_sq_add_cos_sq _)
  have he := Finset.sum_le_sum lower
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at he
  have hc : (X:ℝ) ≤ 10 * I.card := by
    have h : X ≤ 10 * I.card := by unfold I; rw [Nat.card_Icc]; omega
    exact_mod_cast h
  change _ ≤ T
  linarith [small 0 le_rfl (by norm_num), small π pi_pos.le (by linarith [pi_lt_four]),
    small (π/2) (by positivity) (by linarith [pi_lt_four]),
    small (π/2+π) (by positivity) (by linarith [pi_lt_four])]

end
end LocalWaves

open LocalWaves in
theorem Conjectures.TriangleLogSaving.Cy5 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η →
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∃ φ : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) ∧
 (∀ u ∈ Set.Icc 0 L, |iteratedDeriv 2 φ u| ≤ Real.pi*X) ∧
 let t := fun k : ℕ => Real.log ((k:ℝ)/X)
 (∀ j : ℕ, 8 ≤ j → (j:ℝ)^2 ≤ X →
    let h := Real.log (1+1/(j:ℝ))
    let D := fun u => φ (u+h)-φ u
    let I := (Finset.range (X+1)).filter (fun m => j*m ∈ R X ∧ (j+1)*m ∈ R X)
    (∫ u in Set.Icc 0 (L-h), ‖e (D u)-1‖^2) ≤ η*j ∧
    (∑ m ∈ I, ‖e (D (t (j*m)))-1‖^2) ≤ η*X) ∧
 ∀ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X →
   c*X ≤ ∑ k ∈ R X, ‖e (φ (t k))-e (b+σ*t k)‖^2 := by
  refine ⟨1/5000000000, by norm_num, ?_⟩
  intro η hη
  obtain ⟨w,hw,hb⟩ := choose_wave hη
  obtain ⟨X₀,h₀⟩ := exists_nat_gt (w^2+10000*w)
  have h₀' : 100 ≤ X₀ := by
    have : (100:ℝ) ≤ X₀ := by linarith [sq_nonneg w]
    exact_mod_cast this
  refine ⟨X₀, by omega, ?_⟩
  intro X hX
  have hx : (X₀:ℝ) ≤ X := by exact_mod_cast hX
  let φ := fun u : ℝ => sin (w*u)
  have hd : deriv φ = fun u => cos (w*u)*w := by
    funext u
    have hu := (((hasDerivAt_id' u).const_mul w).sin).deriv
    simpa [φ] using hu
  have hd' : iteratedDeriv 2 φ = fun u => (-sin (w*u)*w)*w := by
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,hd]
    funext u
    have hu := ((((hasDerivAt_id' u).const_mul w).cos).mul_const w).deriv
    simpa using hu
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro k
    unfold φ
    fun_prop
  · intro u _
    rw [hd']
    simp only [abs_mul,abs_neg,abs_of_pos (by linarith : 0 < w)]
    have h1 := mul_le_mul_of_nonneg_right (abs_sin_le_one (w*u)) (sq_nonneg w)
    have h2 := mul_le_mul_of_nonneg_right pi_gt_three.le (Nat.cast_nonneg (α := ℝ) X)
    linarith
  intro t
  constructor
  · intro j hj hj2
    exact aggregate hη hj2 hj (hb j hj)
  · intro σ b hs
    rw [hd] at hs
    simp only [mul_zero, cos_zero, one_mul] at hs
    exact oscillation (h₀'.trans hX) hw (by linarith [sq_nonneg w]) hs b
