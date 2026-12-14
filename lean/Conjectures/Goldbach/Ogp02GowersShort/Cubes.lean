import Conjectures.Goldbach.Ogp02GowersShort.Basic

noncomputable section
namespace OGPWindow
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

end OGPWindow
