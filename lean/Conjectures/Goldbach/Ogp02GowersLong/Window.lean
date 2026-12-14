import Mathlib
import Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist
import Conjectures.Goldbach.Anon02Twist

noncomputable section
namespace OGPLongProof
open Finset
open scoped Classical

def B (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b

def extZero (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

theorem ext_pos {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) : extZero f n = f n :=
  ite_eq_right hn.ne'

theorem B.ext_bound {f : ℕ → ℂ} (hf : B f) (n : ℕ) : ‖extZero f n‖ ≤ 1 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [extZero]
  · rw [ext_pos hn]
    exact hf.1 n hn

theorem B.ext_mul {f : ℕ → ℂ} (hf : B f) (a b : ℕ) (hab : Nat.Coprime a b) :
    extZero f (a*b) = extZero f a * extZero f b := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simp [extZero]
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · simp [extZero]
  rw [ext_pos (Nat.mul_pos ha hb), ext_pos ha, ext_pos hb, hf.2 a b ha hb hab]

def verts (s : ℕ) := (univ : Finset (Fin s)).powerset

abbrev Cube (s : ℕ) := ℤ × (Fin s → ℤ)

def pt {s : ℕ} (x : Cube s) (S : Finset (Fin s)) : ℤ := x.1 + ∑ i ∈ S, x.2 i

def cubes (s X : ℕ) : Finset (Cube s) :=
  let I := Icc (1 : ℤ) (X : ℤ)
  let J := Icc (-(X : ℤ)) (X : ℤ)
  (I ×ˢ (Fintype.piFinset (fun _ : Fin s => J))).filter (fun x => ∀ S ∈ verts s, pt x S ∈ I)

def weight (f : ℕ → ℂ) {s : ℕ} (x : Cube s) (S : Finset (Fin s)) : ℂ :=
  if Even S.card then f (pt x S).toNat else star (f (pt x S).toNat)

def total (s X : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ x ∈ cubes s X, ∏ S ∈ verts s, weight f x S

def U (s X : ℕ) (f : ℕ → ℂ) : ℝ :=
  (‖total s X f‖ / (cubes s X).card) ^ (1/(2:ℝ)^s : ℝ)

theorem verts_mem {s : ℕ} (S : Finset (Fin s)) : S ∈ verts s :=
  mem_powerset.mpr (subset_univ _)

theorem cubes_iff {s X : ℕ} {x : Cube s} :
    x ∈ cubes s X ↔ ∀ S, 1 ≤ pt x S ∧ pt x S ≤ (X : ℤ) := by
  constructor
  · intro hx S
    exact mem_Icc.mp ((mem_filter.mp hx).2 S (verts_mem S))
  · intro h
    have hx := h ∅
    simp only [pt, sum_empty, add_zero] at hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hx, Fintype.mem_piFinset.mpr ?_⟩,
      fun S _ => mem_Icc.mpr (h S)⟩
    intro i
    have hi := h {i}
    simp only [pt, sum_singleton] at hi
    exact mem_Icc.mpr (by omega)

theorem cubes_nonempty (s : ℕ) {X : ℕ} (hX : 1 ≤ X) : (cubes s X).Nonempty := by
  refine ⟨(1, fun _ => 0), cubes_iff.mpr ?_⟩
  intro S
  simp only [pt, sum_const_zero, add_zero]
  omega

theorem cube_pos {s X : ℕ} {x : Cube s} (hx : x ∈ cubes s X) (S : Finset (Fin s)) :
    0 < (pt x S).toNat := by
  have := (cubes_iff.mp hx S).1
  omega

theorem cube_le {s X : ℕ} {x : Cube s} (hx : x ∈ cubes s X) (S : Finset (Fin s)) :
    (pt x S).toNat ≤ X := by
  have := (cubes_iff.mp hx S).2
  omega

theorem U_congr {s X : ℕ} {f g : ℕ → ℂ} (h : ∀ n, 0 < n → n ≤ X → f n = g n) :
    U s X f = U s X g := by
  have ht : total s X f = total s X g := by
    refine sum_congr rfl fun x hx => prod_congr rfl fun S _ => ?_
    unfold weight
    rw [h _ (cube_pos hx S) (cube_le hx S)]
  rw [U, U, ht]

theorem U_ext (s X : ℕ) (f : ℕ → ℂ) : U s X (extZero f) = U s X f :=
  U_congr fun _ hn _ => ext_pos hn _

theorem U_nonneg (s X : ℕ) (f : ℕ → ℂ) : 0 ≤ U s X f :=
  Real.rpow_nonneg (by positivity) _

theorem weight_le {s X : ℕ} {f : ℕ → ℂ} (hf : B f) {x : Cube s} (hx : x ∈ cubes s X)
    (S : Finset (Fin s)) : ‖weight f x S‖ ≤ 1 := by
  have h := hf.1 _ (cube_pos hx S)
  unfold weight
  split
  · exact h
  · rwa [norm_star]

theorem total_le {s X : ℕ} {f : ℕ → ℂ} (hf : B f) :
    ‖total s X f‖ ≤ ((cubes s X).card : ℝ) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ cubes s X, (1:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_prod]
      exact prod_le_one₀ (fun S _ => norm_nonneg _) (fun S _ => weight_le hf hx S)
    _ = _ := by simp

theorem U_le_one {s X : ℕ} {f : ℕ → ℂ} (hX : 1 ≤ X) (hf : B f) :
    U s X f ≤ 1 := by
  have hcard : (0:ℝ) < (cubes s X).card := by
    exact_mod_cast card_pos.mpr (cubes_nonempty s hX)
  apply Real.rpow_le_one (by positivity) _ (by positivity)
  exact (div_le_one hcard).mpr (total_le hf)

def primesTo (N : ℕ) := (Icc 2 N).filter Nat.Prime

def penalty (f : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) : ℝ :=
  (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)

def costs (X T : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ primesTo ⌊X/2⌋₊, penalty f χ t p}

def m (X T : ℝ) (f : ℕ → ℂ) : ℝ := sInf (costs X T f)

def m₂ (X : ℕ) (f : ℕ → ℂ) : ℝ := m X ((X : ℝ)^2) f

theorem log_one {X : ℝ} (hX : 16 ≤ X) : 1 ≤ Real.log X := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem loglog_nonneg {X : ℝ} (hX : 16 ≤ X) : 0 ≤ Real.log (Real.log X) :=
  Real.log_nonneg (log_one hX)

theorem mod_one {X : ℝ} (hX : 16 ≤ X) :
    (1:ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) :=
  Real.one_le_rpow (log_one (by nlinarith)) (by norm_num)

theorem costs_nonempty {X T : ℝ} (hX : 16 ≤ X) (hT : 0 ≤ T) (f : ℕ → ℂ) :
    (costs X T f).Nonempty :=
  ⟨_, 1, le_rfl, by simpa using mod_one hX, 1, 0, by simpa using hT, rfl⟩

theorem penalty_range {f : ℕ → ℂ} (hf : B f) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {p : ℕ} (hp : 0 < p) :
    0 ≤ penalty f χ t p ∧ penalty f χ t p ≤ 2 * (1 / (p : ℝ)) := by
  have ex : ‖Complex.exp (-Complex.I * t * Real.log p)‖ = 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have ha : |(f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, ex, mul_one, norm_mul, norm_star]
    simpa using mul_le_mul (hf.1 p hp) (χ.norm_le_one p) (norm_nonneg _) zero_le_one
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  unfold penalty
  rw [← mul_div_assoc, mul_one]
  exact ⟨div_nonneg (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

theorem costs_lower {f : ℕ → ℂ} (hf : B f) {X T r : ℝ} (hr : r ∈ costs X T f) :
    0 ≤ r := by
  obtain ⟨q,_,_,χ,t,_,rfl⟩ := hr
  exact sum_nonneg fun p hp => (penalty_range hf χ t (mem_filter.mp hp).2.pos).1

theorem m_nonneg {f : ℕ → ℂ} (hf : B f) {X T : ℝ} (hX : 16 ≤ X) (hT : 0 ≤ T) :
    0 ≤ m X T f :=
  le_csInf (costs_nonempty hX hT f) (fun _ hr => costs_lower hf hr)

theorem m₂_nonneg {f : ℕ → ℂ} {X : ℕ} (hX : 16 ≤ X) (hf : B f) :
    0 ≤ m₂ X f := by
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast hX
  exact m_nonneg hf hx (sq_nonneg _)

theorem m_le {f : ℕ → ℂ} (hf : B f) {X T : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hQ : (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ)) (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : |t| ≤ T) :
    m X T f ≤ ∑ p ∈ primesTo ⌊X/2⌋₊, penalty f χ t p :=
  csInf_le ⟨0,fun _ hr => costs_lower hf hr⟩ ⟨q,hq,hQ,χ,t,ht,rfl⟩

theorem m_ext (X T : ℝ) (f : ℕ → ℂ) : m X T (extZero f) = m X T f := by
  have h : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∑ p ∈ primesTo ⌊X/2⌋₊, penalty (extZero f) χ t p =
      ∑ p ∈ primesTo ⌊X/2⌋₊, penalty f χ t p := by
    intro q χ t
    refine sum_congr rfl fun p hp => ?_
    unfold penalty
    rw [ext_pos (mem_filter.mp hp).2.pos]
  unfold m costs
  simp only [h]

theorem m_trivial {f : ℕ → ℂ} (hf : B f) {X T : ℝ} (hX : 16 ≤ X) (hT : 0 ≤ T) :
    m X T f ≤ 2 * ∑ p ∈ primesTo ⌊X/2⌋₊, 1 / (p : ℝ) := by
  apply (m_le hf (q := 1) le_rfl (by simpa using mod_one hX) 1
    (t := 0) (by simpa using hT)).trans
  rw [mul_sum]
  exact sum_le_sum fun _ hp => (penalty_range hf _ _ (mem_filter.mp hp).2.pos).2

theorem m_long_le {X : ℕ} {f : ℕ → ℂ} (hX : 16 ≤ X) (hf : B f)
    {Y : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ Real.log X ^ (1/125 : ℝ) / 4)
    {q : ℕ} (hq : 0 < q) (hqY : (q:ℝ) ≤ 2*Y) (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : |t| ≤ Y^10) :
    m₂ X f ≤ ∑ p ∈ primesTo X, penalty (extZero f) χ t p := by
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hlog := log_one hx
  have hy' : 4*Y ≤ Real.log X ^ (1/125 : ℝ) := by linarith
  have hq' : (q : ℝ) ≤ Real.log (2*(X:ℝ)^2) ^ (1/125 : ℝ) :=
    (show (q:ℝ) ≤ Real.log X ^ (1/125:ℝ) by linarith).trans
      (Real.rpow_le_rpow (by linarith) (Real.log_le_log hx0 (by nlinarith)) (by norm_num))
  have ht' : |t| ≤ Real.log X := by
    have hh := pow_le_pow_left₀ (show 0 ≤ Y by linarith)
      (show Y ≤ Real.log X ^ (1/125:ℝ) by linarith) 125
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)] at hh
    norm_num at hh
    exact ht.trans ((pow_le_pow_right₀ hY (by decide : 10 ≤ 125)).trans hh)
  have hsub : primesTo ⌊(X:ℝ)/2⌋₊ ⊆ primesTo X := by
    apply filter_subset_filter
    apply Icc_subset_Icc le_rfl
    exact (Nat.floor_mono (by linarith : (X:ℝ)/2 ≤ X)).trans_eq (Nat.floor_natCast X)
  have ht₂ : |t| ≤ (X : ℝ) ^ 2 := ht'.trans (by
    nlinarith [Real.log_le_sub_one_of_pos hx0])
  apply (m_le hf hq hq' χ ht₂).trans
  calc
    _ ≤ ∑ p ∈ primesTo X, penalty f χ t p :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ hp _ => (penalty_range hf χ t (mem_filter.mp hp).2.pos).1
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      unfold penalty
      rw [ext_pos (mem_filter.mp hp).2.pos]

end OGPLongProof

end

noncomputable section
namespace OGPLongProof
open Finset
open scoped Classical

theorem lower_card_int (s X : ℕ) (hX : 1 ≤ X) :
    ((X-1) / (s+1) + 1) ^ (s+1) ≤ (cubes s X).card := by
  let a := (X-1) / (s+1)
  let I := Icc (1:ℤ) ((a:ℤ) + 1)
  let J := Icc (0:ℤ) (a:ℤ)
  let R := I ×ˢ Fintype.piFinset (fun _ : Fin s => J)
  have ha : (s+1) * a ≤ X - 1 := Nat.mul_div_le _ _
  have ha' : ((s:ℤ)+1)*a + 1 ≤ (X:ℤ) := by
    exact_mod_cast (show (s+1)*a + 1 ≤ X by omega)
  have sub : R ⊆ cubes s X := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_product.mp hx
    obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
    have he : ∀ i, 0 ≤ x.2 i ∧ x.2 i ≤ (a:ℤ) :=
      fun i => mem_Icc.mp (Fintype.mem_piFinset.mp hr i)
    refine cubes_iff.mpr fun S => ?_
    unfold pt
    constructor
    · exact hl1.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => (he i).1))
    · have hsum : ∑ i ∈ S, x.2 i ≤ (s:ℤ) * a := by
        calc
          _ ≤ ∑ _i ∈ S, (a:ℤ) := sum_le_sum fun i _ => (he i).2
          _ = (S.card:ℤ) * a := by simp
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (show S.card ≤ s by simpa using S.card_le_univ)
      linarith
  have hI : I.card = a+1 := by
    unfold I
    rw [Int.card_Icc, add_sub_cancel_right, ← Nat.cast_add_one, Int.toNat_natCast]
  have hJ : J.card = a+1 := by
    unfold J
    rw [Int.card_Icc, sub_zero, ← Nat.cast_add_one, Int.toNat_natCast]
  have hc : R.card = (a+1) ^ (s+1) := by
    unfold R
    rw [card_product, Fintype.card_piFinset, hI, prod_const, hJ, card_univ, Fintype.card_fin,
      pow_succ, mul_comm]
  exact hc ▸ card_le_card sub

theorem lower_card (s X : ℕ) (hX : 1 ≤ X) :
    ((X:ℝ) / ((s:ℝ) + 1)) ^ (s+1) ≤ ((cubes s X).card : ℝ) := by
  have he : X - 1 < ((X-1)/(s+1)+1)*(s+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < s+1)).mp (lt_add_one _)
  have hx : X ≤ ((X-1)/(s+1)+1)*(s+1) := by omega
  have hh : (X:ℝ) / ((s:ℝ)+1) ≤ (((X-1)/(s+1)+1:ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hx
  exact (pow_le_pow_left₀ (by positivity) hh _).trans (by exact_mod_cast lower_card_int s X hX)

theorem U_pow (s X : ℕ) (f : ℕ → ℂ) :
    U s X f ^ (2^s : ℕ) = ‖total s X f‖ / (cubes s X).card := by
  unfold U
  rw [one_div, ← show (((2^s : ℕ) : ℝ)) = (2:ℝ)^s by push_cast; rfl]
  exact Real.rpow_inv_natCast_pow (by positivity) (by positivity)

theorem large_total {s X : ℕ} {f : ℕ → ℂ} {η : ℝ} (hX : 1 ≤ X)
    (hp : 0 ≤ η) (h : η ≤ U s X f) :
    η ^ (2^s : ℕ) * ((X:ℝ) / ((s:ℝ)+1)) ^ (s+1) ≤ ‖total s X f‖ := by
  have hpos : (0:ℝ) < (cubes s X).card := by exact_mod_cast card_pos.mpr (cubes_nonempty s hX)
  have hh := pow_le_pow_left₀ hp h (2^s)
  rw [U_pow] at hh
  exact (mul_le_mul_of_nonneg_left (lower_card s X hX) (by positivity : 0 ≤ η ^ (2^s:ℕ))).trans
    ((le_div_iff₀ hpos).mp hh)

def bits {s : ℕ} (S : Finset (Fin s)) (i : Fin s) : Bool := decide (i ∈ S)

def support {s : ℕ} (ε : Fin s → Bool) : Finset (Fin s) := univ.filter fun i => ε i

theorem support_bits {s : ℕ} (S : Finset (Fin s)) : support (bits S) = S := by
  ext i
  simp [support,bits]

theorem bits_support {s : ℕ} (ε : Fin s → Bool) : bits (support ε) = ε := by
  funext i
  simp [support,bits]

def vertex {s : ℕ} {G : Type} [AddCommMonoid G] (x : G) (h : Fin s → G)
    (ε : Fin s → Bool) : G := x + ∑ i, if ε i then h i else 0

theorem vertex_bits {s : ℕ} (x : Cube s) (S : Finset (Fin s)) :
    vertex x.1 x.2 (bits S) = pt x S := by
  simp [vertex,bits,pt]

def box (s X : ℕ) : Finset (Cube s) :=
  (Icc 1 (X : ℤ) ×ˢ
    Fintype.piFinset (fun _ : Fin s => Icc (-((X:ℤ)-1)) ((X:ℤ)-1))).filter
      (fun x => ∀ ε ∈ (univ : Finset (Fin s → Bool)),
        1 ≤ vertex x.1 x.2 ε ∧ vertex x.1 x.2 ε ≤ (X:ℤ))

theorem box_eq (s X : ℕ) : box s X = cubes s X := by
  ext x
  rw [cubes_iff]
  constructor
  · intro hx S
    have h := (mem_filter.mp hx).2 (bits S) (mem_univ _)
    simpa only [vertex_bits] using h
  · intro h
    have hb := h ∅
    simp only [pt,sum_empty,add_zero] at hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hb,Fintype.mem_piFinset.mpr ?_⟩,?_⟩
    · intro i
      have he := h {i}
      simp only [pt,sum_singleton] at he
      exact mem_Icc.mpr (by omega)
    · intro ε _
      simpa only [← vertex_bits, bits_support] using h (support ε)

def factor {s : ℕ} {G : Type} [AddCommMonoid G] (w : G → ℂ) (x : G) (h : Fin s → G)
    (ε : Fin s → Bool) : ℂ :=
  if Odd (support ε).card then star (w (vertex x h ε)) else w (vertex x h ε)

def integerTotal (s X : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ x ∈ box s X, ∏ ε : Fin s → Bool, factor (fun n : ℤ => f n.toNat) x.1 x.2 ε

theorem integer_total (s X : ℕ) (f : ℕ → ℂ) : total s X f = integerTotal s X f := by
  unfold total integerTotal
  rw [box_eq]
  refine sum_congr rfl fun x _ => ?_
  refine prod_bij' (fun S _ => bits S) (fun ε _ => support ε)
    (fun _ _ => mem_univ _) (fun _ _ => verts_mem _) (fun S _ => support_bits S)
    (fun ε _ => bits_support ε) ?_
  intro S _
  simp only [factor,weight,support_bits,vertex_bits,← Nat.not_even_iff_odd,ite_not]

def zeroMod {R : ℕ} (X : ℕ) (f : ℕ → ℂ) (x : ZMod R) : ℂ :=
  if 1 ≤ x.val ∧ x.val ≤ X then f x.val else 0

def cyclicTotal (s : ℕ) {R : ℕ} [NeZero R] (w : ZMod R → ℂ) : ℂ :=
  ∑ x : ZMod R, ∑ h : Fin s → ZMod R, ∏ ε : Fin s → Bool, factor w x h ε

theorem zeroMod_bound {X R : ℕ} {f : ℕ → ℂ} (hf : B f) (x : ZMod R) :
    ‖zeroMod X f x‖ ≤ 1 := by
  unfold zeroMod
  split
  · next h => exact hf.1 _ h.1
  · simp

end OGPLongProof

end

noncomputable section
namespace OGPLongProof
open Finset
open scoped Classical

theorem transfer {s X R : ℕ} [NeZero R] (hs : 2 ≤ s) (hX : 1 ≤ X)
    (hR : 4*X < R) (f : ℕ → ℂ) :
    total s X f = cyclicTotal s (zeroMod (R := R) X f) := by
  rw [integer_total]
  have ht := Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist s X R hs hX hR
  dsimp only at ht
  unfold integerTotal cyclicTotal box factor vertex support zeroMod
  convert ht.1 f using 1 <;> congr!

theorem transfer_card {s X R : ℕ} [NeZero R] (hs : 2 ≤ s) (hX : 1 ≤ X)
    (hR : 4*X < R) :
    ((cubes s X).card : ℂ) = cyclicTotal s (zeroMod (R := R) X (fun _ => 1)) := by
  rw [← transfer hs hX hR]
  simp [total,weight]

theorem polynomial_invariance {s X : ℕ} (hs : 2 ≤ s) (hX : 1 ≤ X)
    (f : ℕ → ℂ) (P : Polynomial ℝ) (hP : P.natDegree < s) :
    U s X (fun n => f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ)))
      = U s X f := by
  have : NeZero (5*X) := ⟨by omega⟩
  have ht := Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist
    s X (5*X) hs hX (by omega)
  dsimp only at ht
  unfold U
  rw [integer_total,integer_total]
  have he : integerTotal s X (fun n =>
      f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ))) =
      integerTotal s X f := by
    unfold integerTotal box factor vertex support
    convert ht.2 f P hP using 1 <;> congr!
  rw [he]

end OGPLongProof

end

noncomputable section
namespace OGPLongProof
open Finset
open scoped Classical

def LargeAP (X : ℕ) (f : ℕ → ℂ) (Y : ℝ) : Prop :=
  ∃ u d k : ℕ, 1 ≤ u ∧ 0 < d ∧ 0 < k ∧ u+(k-1)*d ≤ X ∧
    (X : ℝ)/Y ≤ ‖∑ i ∈ range k, f (u+i*d)‖

theorem LargeAP.mono {X : ℕ} {f : ℕ → ℂ} {Y Z : ℝ} (h : LargeAP X f Y)
    (hY : 0 < Y) (hYZ : Y ≤ Z) : LargeAP X f Z := by
  obtain ⟨u,d,k,hu,hd,hk,hle,hs⟩ := h
  exact ⟨u,d,k,hu,hd,hk,hle,(div_le_div_of_nonneg_left (by positivity) hY hYZ).trans hs⟩

theorem LargeAP.ext {X : ℕ} {f : ℕ → ℂ} {Y : ℝ} (h : LargeAP X f Y) :
    LargeAP X (extZero f) Y := by
  obtain ⟨u,d,k,hu,hd,hk,hle,hs⟩ := h
  refine ⟨u,d,k,hu,hd,hk,hle,?_⟩
  have he : ∑ i ∈ range k, extZero f (u+i*d) = ∑ i ∈ range k, f (u+i*d) := by
    exact sum_congr rfl fun i _ => ext_pos (by omega) _
  rwa [he]

theorem mertens_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f →
      m₂ X f ≤ D + 2 * Real.log (Real.log X) := by
  obtain ⟨M,C,hC,H⟩ := OAI.JointDickman.primeReciprocalMertensInput
  refine ⟨1 + 2 * (|M| + C), by linarith [abs_nonneg M], ?_⟩
  intro X f hX hf
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hhalf : 1 ≤ Real.log ((X:ℝ) / 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_le_log (by linarith : 0 < Real.log ((X:ℝ)/2))
    (Real.log_le_log (by linarith : (0:ℝ) < X/2) (by linarith : (X:ℝ)/2 ≤ X))
  have hc : C / Real.log ((X:ℝ)/2) ≤ C := div_le_self hC hhalf
  have h := (abs_le.mp (H ((X:ℝ)/2) (by linarith))).2
  apply (m_trivial hf hx (sq_nonneg _)).trans
  unfold primesTo
  linarith [le_abs_self M]

theorem ap_distance :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
      (m₂ X f ≤ D + 2 * Real.log (Real.log X)) ∧
      ∀ Y : ℝ, 1 ≤ Y → LargeAP X f Y → m₂ X f ≤ D + 250 * Real.log Y := by
  obtain ⟨D,hD,htr⟩ := mertens_bound
  obtain ⟨A,C,hA,N,ht⟩ := Conjectures.Goldbach.Anon02Twist
  have hA0 : 0 < A := by linarith
  have ha := Real.log_nonneg hA.le
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let K := D + 2 * N + |C| + 250 * (Real.log 4 + Real.log A)
  have dk : D ≤ K := by unfold K; linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) N]
  refine ⟨K,hD.trans dk,?_⟩
  intro X f hX hf h1
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have hxlog := log_one hx
  have htriv := htr X f hX hf
  refine ⟨by linarith,?_⟩
  intro Y hY hbig
  have hY0 : 0 < Y := by linarith
  have hy := Real.log_nonneg hY
  unfold K
  by_cases hN : N ≤ X
  · by_cases hw : A * Y ≤ Real.log X ^ (1/125:ℝ) / 4
    · have hAY : A ≤ A * Y := le_mul_of_one_le_right hA0.le hY
      have hyA : Y ≤ A * Y := le_mul_of_one_le_left hY0.le hA.le
      obtain ⟨u,d,k,hu,hd,hk,hend,hbig'⟩ := (hbig.mono hY0 hyA).ext
      obtain ⟨q,hq,hqY,χ,t,htY,hcost⟩ :=
        ht X u d k (A*Y) (extZero f) hN hAY hw hu hd hk hend hf.ext_bound
          ((ext_pos Nat.one_pos f).trans h1) hf.ext_mul hbig'
      have hm := (m_long_le hX hf (hA.le.trans hAY) hw hq hqY χ htY).trans hcost
      rw [Real.log_mul hA0.ne' hY0.ne'] at hm
      linarith [le_abs_self C, Nat.cast_nonneg (α := ℝ) N]
    · have hr : Real.log X ^ (1/125:ℝ) ≤ 4 * (A * Y) := by linarith
      have hl := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) _) hr
      rw [Real.log_rpow (by linarith), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul hA0.ne' hY0.ne'] at hl
      linarith [abs_nonneg C, Nat.cast_nonneg (α := ℝ) N]
  · have hxn : (X:ℝ) ≤ N := by exact_mod_cast (not_le.mp hN).le
    have hll := Real.log_le_sub_one_of_pos (show 0 < Real.log X by linarith)
    linarith [Real.log_le_sub_one_of_pos hx0, abs_nonneg C]

def height (η : ℝ) : ℝ := 1 - Real.log η

theorem height_one {η : ℝ} (hp : 0 < η) (hl : η ≤ 1) : 1 ≤ height η := by
  unfold height
  linarith [Real.log_nonpos hp.le hl]

def Detection (s : ℕ) (E : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    ∀ η : ℝ, 0 < η → η ≤ U s X f →
      Real.log (Real.log X) ≤ K * height η ^ E ∨
        LargeAP X f (Real.exp (K * height η ^ E))

def Bound (s : ℕ) (E : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    U s X f ≤ C * Real.exp (-c * (m₂ X f) ^ (1/E))

theorem Detection.bound {s : ℕ} {E : ℝ} (hE : 1 ≤ E) (hd : Detection s E) :
    Bound s E := by
  obtain ⟨K,hK,h⟩ := hd
  obtain ⟨D,hD,ha⟩ := ap_distance
  let T := D + 250 * K
  have hT : 0 < T := by unfold T; linarith
  have he : 0 < E := by linarith
  have ht := Real.rpow_pos_of_pos hT (1/E)
  refine ⟨Real.exp 1, (T ^ (1/E))⁻¹, Real.exp_pos _, inv_pos.mpr ht, ?_⟩
  intro X f hX hf h1
  rcases eq_or_lt_of_le (U_nonneg s X f) with h0 | hu
  · rw [← h0]
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hhu := height_one hu (U_le_one (by omega : 1 ≤ X) hf)
  have hr := Real.one_le_rpow hhu he.le
  have hcost : m₂ X f ≤ T * height (U s X f) ^ E := by
    obtain ⟨htr,hap⟩ := ha X f hX hf h1
    have hD' := le_mul_of_one_le_right (show 0 ≤ D by linarith) hr
    have hp : 0 ≤ K * height (U s X f) ^ E := mul_nonneg hK.le (by linarith)
    unfold T
    rcases h X f hX hf h1 _ hu le_rfl with hl | hl
    · linarith
    · have hy := hap _ (Real.one_le_exp hp) hl
      rw [Real.log_exp] at hy
      linarith
  have hroot := Real.rpow_le_rpow (m₂_nonneg hX hf) hcost (by positivity : 0 ≤ 1/E)
  rw [Real.mul_rpow hT.le (by linarith : 0 ≤ height (U s X f) ^ E),
    one_div, Real.rpow_rpow_inv (by linarith : 0 ≤ height (U s X f)) he.ne'] at hroot
  have hh : (T ^ (1/E))⁻¹ * m₂ X f ^ (1/E) ≤ height (U s X f) := by
    rw [inv_mul_le_iff₀ ht, one_div]
    exact hroot
  rw [← Real.exp_add, ← Real.log_le_iff_le_exp hu]
  unfold height at hh
  linarith

end OGPLongProof

end

noncomputable section
namespace OGPLongProof
open Finset
open scoped Classical

def twistSum (X : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, f n * Complex.exp (((2 * Real.pi * (α * n) : ℝ) : ℂ) * Complex.I)

section
variable {R : ℕ} [NeZero R]

def corr (w : ZMod R → ℂ) (h : ZMod R) :=
  ∑ x, w (x+h) * star (w x)

omit [NeZero R] in
theorem square_prod (w : ZMod R → ℂ) (x h k : ZMod R) :
    ∏ ε : Fin 2 → Bool, factor w x ![h,k] ε =
      star (w (x+h) * star (w x)) * (w (x+k+h) * star (w (x+k))) := by
  rw [← (finTwoArrowEquiv Bool).symm.prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change factor w x ![h,k] ![true,true] * factor w x ![h,k] ![true,false] *
    (factor w x ![h,k] ![false,true] * factor w x ![h,k] ![false,false]) = _
  have htt : ¬Odd (support ![true,true]).card := by decide
  have htf : Odd (support ![true,false]).card := by decide
  have hft : Odd (support ![false,true]).card := by decide
  have hff : ¬Odd (support ![false,false]).card := by decide
  simp only [factor,ite_eq_left htf,ite_eq_left hft,ite_eq_right htt,ite_eq_right hff,vertex,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ite_false,
    ite_true, add_zero, zero_add, star_mul', star_star]
  rw [show x + (h+k) = x+k+h by abel]
  ring

theorem square_total (w : ZMod R → ℂ) :
    cyclicTotal 2 w = ((∑ h, ‖corr w h‖ ^ 2 : ℝ) : ℂ) := by
  have hh (x : ZMod R) :
      (∑ v : Fin 2 → ZMod R, ∏ ε, factor w x v ε) =
      ∑ h, ∑ k, star (w (x+h) * star (w x)) * (w (x+k+h) * star (w (x+k))) := by
    rw [← (finTwoArrowEquiv (ZMod R)).symm.sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun h _ => sum_congr rfl fun k _ => square_prod w x h k
  unfold cyclicTotal
  simp_rw [hh]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm, ← Complex.star_def]
  unfold corr
  rw [star_sum, sum_mul_sum]
  refine sum_congr rfl fun x _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun k => rfl)

theorem corr_dft (w : ZMod R → ℂ) (k : ZMod R) :
    ZMod.dft (corr w) k = ((‖ZMod.dft w k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm, ← Complex.star_def]
  simp only [ZMod.dft_apply, smul_eq_mul, corr, star_sum, star_mul']
  rw [sum_mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => ?_)
  change ZMod.stdAddChar (-(h*k)) * (w (x+h) * star (w x)) =
    star (ZMod.stdAddChar (-(x*k))) * star (w x) * (ZMod.stdAddChar (-((x+h)*k)) * w (x+h))
  have hid : ZMod.stdAddChar (-(h*k)) =
      star (ZMod.stdAddChar (-(x*k))) * ZMod.stdAddChar (-((x+h)*k)) := by
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hid]
  ring

theorem parseval (w : ZMod R → ℂ) :
    (∑ k, ‖ZMod.dft w k‖ ^ 2) = (R:ℝ) * ∑ x, ‖w x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← corr_dft]
  rw [← ZMod.dft_apply_zero, ZMod.dft_dft, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [smul_eq_mul, neg_zero, corr, Complex.ofReal_sum, add_zero, Complex.star_def,
    Complex.mul_conj, Complex.sq_norm]

theorem fourth (w : ZMod R → ℂ) :
    (∑ k, ‖ZMod.dft w k‖ ^ 4) = (R:ℝ) * ‖cyclicTotal 2 w‖ := by
  rw [square_total, Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), ← parseval]
  refine sum_congr rfl fun k _ => ?_
  rw [corr_dft,Complex.norm_of_nonneg (sq_nonneg _)]
  ring

theorem exists_max_coeff (w : ZMod R → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ∃ k, ‖cyclicTotal 2 w‖ ≤ R * ‖ZMod.dft w k‖ ^ 2 := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun k => ‖ZMod.dft w k‖) univ_nonempty
  have hr : (0:ℝ) < R := by exact_mod_cast (NeZero.pos R)
  have hmass : (∑ x, ‖w x‖ ^ 2) ≤ (R:ℝ) := by
    calc
      _ ≤ ∑ _x : ZMod R, (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hw x) 2
      _ = _ := by simp [ZMod.card]
  refine ⟨k, (mul_le_mul_iff_right₀ hr).mp ?_⟩
  rw [← fourth]
  calc
    _ ≤ ∑ j, ‖ZMod.dft w k‖ ^ 2 * ‖ZMod.dft w j‖ ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      rw [show ‖ZMod.dft w j‖ ^ 4 = ‖ZMod.dft w j‖ ^ 2 * ‖ZMod.dft w j‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk j hj) 2) (sq_nonneg _)
    _ = ‖ZMod.dft w k‖ ^ 2 * (R * ∑ x, ‖w x‖ ^ 2) := by rw [← mul_sum, parseval]
    _ ≤ ‖ZMod.dft w k‖ ^ 2 * (R * (R:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hr.le) (sq_nonneg _)
    _ = _ := by ring

theorem zero_dft {X : ℕ} (h : X < R) (f : ℕ → ℂ) (k : ZMod R) :
    ZMod.dft (zeroMod X f) k = twistSum X f (-((k.val:ℝ) / R)) := by
  let S := (univ : Finset (ZMod R)).filter fun x => 1 ≤ x.val ∧ x.val ≤ X
  have hs : ∀ x : ZMod R, x ∈ S ↔ 1 ≤ x.val ∧ x.val ≤ X :=
    fun x => mem_filter.trans (and_iff_right (mem_univ _))
  rw [ZMod.dft_apply]
  refine (sum_subset (subset_univ S) ?_).symm.trans ?_
  · intro x _ hx
    rw [hs] at hx
    simp only [zeroMod,ite_eq_right hx,smul_zero]
  unfold twistSum
  refine sum_nbij' ZMod.val (fun n => (n : ZMod R))
    (fun x hx => mem_Icc.mpr ((hs x).mp hx)) ?_ (fun _ _ => ZMod.natCast_zmod_val _)
    (fun n hn => ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt h)) ?_
  · intro n hn
    rw [hs, ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt h)]
    exact mem_Icc.mp hn
  · intro x hx
    rw [zeroMod,ite_eq_left ((hs x).mp hx),smul_eq_mul,mul_comm]
    congr 1
    have ha : -(x*k) = ((-((x.val:ℤ)*k.val) : ℤ) : ZMod R) := by
      simp only [Int.cast_neg,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [ha,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring

end

theorem fourier_extract {X : ℕ} {f : ℕ → ℂ} {η : ℝ} (hX : 1 ≤ X)
    (hf : B f) (hη : 0 < η) (hu : η ≤ U 2 X f)
    [NeZero (5*X)] (ht : total 2 X f = cyclicTotal 2 (zeroMod (R := 5*X) X f)) :
    ∃ α : ℝ, η ^ 2 * X / 16 ≤ ‖twistSum X f α‖ := by
  obtain ⟨k,hk⟩ := exists_max_coeff (zeroMod (R := 5*X) X f) (zeroMod_bound hf)
  have hh := (large_total hX hη.le hu).trans (ht ▸ hk : ‖total 2 X f‖ ≤ _)
  rw [zero_dft (by omega)] at hh
  refine ⟨-((k.val:ℝ)/((5*X:ℕ):ℝ)), ?_⟩
  norm_num at hh ⊢
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 5*X by positivity)).mp
  nlinarith only [hh, show 0 ≤ η ^ 4 * (X:ℝ) ^ 3 by positivity]

end OGPLongProof

end
