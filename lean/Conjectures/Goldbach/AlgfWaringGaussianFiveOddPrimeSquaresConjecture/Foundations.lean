import Mathlib

section

/- Finite sums used in the Gaussian five-squares argument. -/
namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

def pairToG : (ℤ × ℤ) ↪ GaussianInt where
  toFun u := ⟨u.1,u.2⟩
  inj' := by
    intro a b h
    exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

def box (X : ℕ) : Finset GaussianInt :=
  ((Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Icc (-(X : ℤ)) (X : ℤ))).map pairToG

theorem mem_box {X : ℕ} {z : GaussianInt} :
    z ∈ box X ↔ z.re.natAbs ≤ X ∧ z.im.natAbs ≤ X := by
  rw [box, mem_map]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    simp only [mem_product, mem_Icc] at h
    change a.natAbs ≤ X ∧ b.natAbs ≤ X
    omega
  · intro h
    refine ⟨(z.re,z.im), ?_, rfl⟩
    simp only [mem_product, mem_Icc]
    omega

def phase (α : ℂ) (z : GaussianInt) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((α * (z : ℂ)).re : ℂ))

def primeBox (X : ℕ) : Finset GaussianInt :=
  (box X).filter (fun z => Prime z ∧ Odd (z.re + z.im))

def primeSum (X : ℕ) (α : ℂ) : ℂ :=
  ∑ z ∈ primeBox X, (Real.log (‖(z:ℂ)‖^2) : ℂ) * phase α (z^2)

def plainSum (X : ℕ) (α : ℂ) : ℂ :=
  ∑ z ∈ box X, phase α (z^2)

def NearRational (X A : ℕ) (α : ℂ) : Prop :=
  ∃ a q : GaussianInt, q ≠ 0 ∧ IsCoprime a q ∧
    ‖(q : ℂ)‖ ≤ (Real.log X)^A ∧
    ‖α - (a:ℂ)/(q:ℂ)‖ ≤ (Real.log X)^A / (X:ℝ)^2

theorem phase_add (α : ℂ) (x y : GaussianInt) :
    phase α (x+y) = phase α x * phase α y := by
  simp only [phase, GaussianInt.toComplex_add, mul_add, Complex.add_re, Complex.ofReal_add,
    Complex.exp_add]

theorem phase_add_left (α β : ℂ) (x : GaussianInt) :
    phase (α+β) x = phase α x * phase β x := by
  simp only [phase, add_mul, Complex.add_re, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_norm (α : ℂ) (z : GaussianInt) : ‖phase α z‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem phase_zero (α : ℂ) : phase α 0 = 1 := by simp [phase]

theorem phase_neg (α : ℂ) (z : GaussianInt) :
    phase α (-z) = (phase α z)⁻¹ := by
  unfold phase
  rw [map_neg, mul_neg, Complex.neg_re, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

theorem phase_sub (α : ℂ) (x y : GaussianInt) :
    phase α (x-y) = phase α x / phase α y := by
  rw [sub_eq_add_neg, phase_add, phase_neg, div_eq_mul_inv]

theorem phase_cast (w z : GaussianInt) : phase (w : ℂ) z = 1 := by
  rw [phase, ← GaussianInt.toComplex_mul, ← GaussianInt.intCast_re, Complex.ofReal_intCast,
    mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

end
end GaussianFive

end

section

/- Count ordered factorizations, with units and associates retained. -/
namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

def tau (j : ℕ) (z : GaussianInt) : ℕ :=
  Nat.card {u : Fin j → GaussianInt // ∏ i, u i = z}

theorem box_card (n : ℕ) : (box n).card = (2*n+1)^2 := by
  rw [box, card_map, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem box_mono {m n : ℕ} (hmn : m ≤ n) : box m ⊆ box n := by
  intro z hz
  exact mem_box.mpr ⟨(mem_box.mp hz).1.trans hmn, (mem_box.mp hz).2.trans hmn⟩

theorem absCast (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem coord_norm (z : GaussianInt) :
    (z.re.natAbs : ℝ) ≤ ‖(z:ℂ)‖ ∧ (z.im.natAbs : ℝ) ≤ ‖(z:ℂ)‖ := by
  rw [absCast, absCast, GaussianInt.intCast_re, GaussianInt.intCast_im]
  exact ⟨Complex.abs_re_le_norm _, Complex.abs_im_le_norm _⟩

theorem box_of_norm {Y : ℝ} {z : GaussianInt} (h : ‖(z:ℂ)‖ ≤ Y) :
    z ∈ box ⌊Y⌋₊ :=
  mem_box.mpr ⟨Nat.le_floor ((coord_norm z).1.trans h), Nat.le_floor ((coord_norm z).2.trans h)⟩

theorem box_norm {n : ℕ} {z : GaussianInt} (h : z ∈ box n) :
    ‖(z:ℂ)‖ ≤ 2 * n := by
  obtain ⟨ha,hb⟩ := mem_box.mp h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im, ← absCast, ← absCast, two_mul]
  exact add_le_add (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb)

theorem norm_one_le {z : GaussianInt} (h : z ≠ 0) : 1 ≤ ‖(z:ℂ)‖ := by
  have hn : 1 ≤ z.norm := GaussianInt.norm_pos.mpr h
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [one_pow, Complex.sq_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast hn

theorem dvd_norm_le {z w : GaussianInt} (hw : w ≠ 0) (h : z ∣ w) :
    ‖(z:ℂ)‖ ≤ ‖(w:ℂ)‖ := by
  obtain ⟨v,rfl⟩ := h
  rw [GaussianInt.toComplex_mul, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (norm_one_le (right_ne_zero_of_mul hw))

abbrev Packs (j : ℕ) (Y : ℝ) :=
  {u : Fin j → GaussianInt // (∏ i, u i) ≠ 0 ∧ ‖((∏ i, u i : GaussianInt):ℂ)‖ ≤ Y}

theorem pack_norm {j : ℕ} {Y : ℝ} (u : Packs j Y) (i : Fin j) : ‖(u.val i:ℂ)‖ ≤ Y :=
  (dvd_norm_le u.property.1 (dvd_prod_of_mem u.val (mem_univ i))).trans u.property.2

instance packs_finite (j : ℕ) (Y : ℝ) : Finite (Packs j Y) := by
  let f : Packs j Y → Fin j → ↥(box ⌊Y⌋₊) :=
    fun u i => ⟨u.val i, box_of_norm (pack_norm u i)⟩
  refine Finite.of_injective f ?_
  intro a b h
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

theorem factor_finite (j : ℕ) {z : GaussianInt} (hz : z ≠ 0) :
    Finite {u : Fin j → GaussianInt // ∏ i, u i = z} := by
  let f : {u : Fin j → GaussianInt // ∏ i, u i = z} → Packs j ‖(z:ℂ)‖ :=
    fun u => ⟨u.val, by rw [u.property]; exact ⟨hz, le_rfl⟩⟩
  refine Finite.of_injective f ?_
  intro a b h
  exact Subtype.ext (congrArg (fun v : Packs j ‖(z:ℂ)‖ => v.val) h)

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

theorem box_zero : box 0 = {0} := by
  ext z
  rw [mem_box, mem_singleton]
  constructor
  · intro h
    ext <;> change _ = (0:ℤ) <;> omega
  · rintro rfl
    exact ⟨by decide,by decide⟩

theorem shell_size (n : ℕ) : (box (n+1) \ box n).card = 8*(n+1) := by
  rw [card_sdiff_of_subset (box_mono (Nat.le_succ n)), box_card, box_card]
  have h : (2*(n+1)+1)^2 = (2*n+1)^2 + 8*(n+1) := by ring
  rw [h, Nat.add_sub_cancel_left]

theorem shell_low {n : ℕ} {z : GaussianInt} (h : z ∉ box n) :
    (n:ℝ)+1 ≤ ‖(z:ℂ)‖ := by
  rw [mem_box] at h
  have hn : n+1 ≤ z.re.natAbs ∨ n+1 ≤ z.im.natAbs := by omega
  rcases hn with ha | hb
  · exact le_trans (by exact_mod_cast ha) (coord_norm z).1
  · exact le_trans (by exact_mod_cast hb) (coord_norm z).2

theorem box_harmonic (n : ℕ) :
    ∑ z ∈ box n, 1 / ‖(z:ℂ)‖^2 ≤ 8 * (harmonic n : ℝ) := by
  induction n with
  | zero => simp [box_zero]
  | succ n ih =>
    have h : ∑ z ∈ box (n+1) \ box n, 1 / ‖(z:ℂ)‖^2 ≤ 8 * ((n:ℝ)+1)⁻¹ := by
      calc
        _ ≤ ∑ _z ∈ box (n+1) \ box n, 1 / ((n:ℝ)+1)^2 := by
          apply sum_le_sum
          intro z hz
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (shell_low (mem_sdiff.mp hz).2) 2)
        _ = _ := by
          rw [sum_const, shell_size, nsmul_eq_mul]
          push_cast
          field_simp
    rw [← sum_sdiff (box_mono (Nat.le_succ n)), harmonic_succ]
    push_cast
    linarith

theorem disc_harmonic {Y : ℝ} (hY : 1 ≤ Y) {s : Finset GaussianInt}
    (hs : ∀ z ∈ s, ‖(z:ℂ)‖ ≤ Y) :
    ∑ z ∈ s, 1 / ‖(z:ℂ)‖^2 ≤ 16 * log (2*Y) := by
  have h : s ⊆ box ⌊Y⌋₊ := fun z hz => box_of_norm (hs z hz)
  refine (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)).trans ?_
  apply (box_harmonic _).trans
  rw [log_mul (by norm_num) (by linarith)]
  linarith [log_nonneg hY, harmonic_floor_le_one_add_log Y hY, log_two_gt_d9]

end
end GaussianFive

end

section

namespace GaussianFive
open Finset
open scoped Classical
noncomputable section

/- Split a divisor of an ordered product among the factors. -/
private theorem factor_split {n : ℕ} (hn : 1 ≤ n) {a : GaussianInt}
    (g : Fin n → GaussianInt) (h : a ∣ ∏ i, g i) :
    ∃ b c : Fin n → GaussianInt, (∏ i, b i) = a ∧ ∀ i, g i = b i * c i := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [Fin.prod_univ_one] at h
      obtain ⟨d,hd⟩ := h
      refine ⟨fun _ => a, fun _ => d, by simp, ?_⟩
      intro i
      fin_cases i
      exact hd
    | succ n =>
      rw [Fin.prod_univ_succ] at h
      obtain ⟨x,y,⟨u,hu⟩,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
      obtain ⟨b,c,hb,hbc⟩ := ih (by omega) (fun i => g i.succ) hy
      refine ⟨Fin.cons x b, Fin.cons u c, ?_, ?_⟩
      · rw [Fin.prod_cons, hb]
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hu
        | succ i => simpa using hbc i

/- Common matrix refinement of two factorizations of a nonzero number. -/
theorem factor_matrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m → GaussianInt) (g : Fin n → GaussianInt)
    (hp : ∏ i, f i = ∏ j, g j) (h0 : ∏ i, f i ≠ 0) :
    ∃ a : Fin m → Fin n → GaussianInt, (∀ i, ∏ j, a i j = f i) ∧ (∀ j, ∏ i, a i j = g j) := by
  induction m generalizing g with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Fin.prod_univ_one] at hp
      refine ⟨fun _ => g, ?_, fun j => by simp⟩
      intro i
      fin_cases i
      exact hp.symm
    | succ m =>
      rw [Fin.prod_univ_succ] at hp h0
      obtain ⟨b,c,hb,hbc⟩ := factor_split hn g (show f 0 ∣ ∏ j, g j from ⟨_, hp.symm⟩)
      have hc : ∏ i : Fin (m+1), f i.succ = ∏ j, c j := by
        apply mul_left_cancel₀ (left_ne_zero_of_mul h0)
        rw [hp, ← hb, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ => hbc j
      obtain ⟨a,hr,ht⟩ := ih (by omega) (fun i => f i.succ) c hc (right_ne_zero_of_mul h0)
      refine ⟨Fin.cons b a, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hb
        | succ i => simpa using hr i
      · intro j
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ht, hbc j]

theorem tau_mul_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {z : GaussianInt} (hz : z ≠ 0) : tau m z * tau n z ≤ tau (m*n) z := by
  let F (k : ℕ) := {u : Fin k → GaussianInt // ∏ i, u i = z}
  have : Finite (F (m*n)) := factor_finite _ hz
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  have h (p : F m × F n) :
      ∃ a : Fin m → Fin n → GaussianInt, (∀ i, ∏ j, a i j = p.1.val i) ∧
          (∀ j, ∏ i, a i j = p.2.val j) :=
    factor_matrix hm hn p.1.val p.2.val (p.1.property.trans p.2.property.symm)
      (p.1.property.trans_ne hz)
  choose a ha hb using h
  let v (p : F m × F n) (k : Fin (m*n)) := a p (e.symm k).1 (e.symm k).2
  have hv (p : F m × F n) (i : Fin m) (j : Fin n) : v p (e (i,j)) = a p i j := by
    simp [v]
  have hv' (p : F m × F n) : ∏ k, v p k = z := by
    rw [← e.prod_comp (v p), Fintype.prod_prod_type]
    simp only [hv, ha]
    exact p.1.property
  let φ : F m × F n → F (m*n) := fun p => ⟨v p, hv' p⟩
  change Nat.card (F m) * Nat.card (F n) ≤ Nat.card (F (m*n))
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective φ ?_
  intro p q hpq
  have h1 : v p = v q := congrArg (fun u : F (m*n) => u.val) hpq
  have h2 : a p = a q := by
    funext i j
    rw [← hv, ← hv, h1]
  apply Prod.ext
  · apply Subtype.ext
    funext i
    rw [← ha, ← ha, h2]
  · apply Subtype.ext
    funext j
    rw [← hb, ← hb, h2]

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

def nonzeroDisc (Y : ℝ) : Finset GaussianInt :=
  (box ⌊Y⌋₊).filter fun z => z ≠ 0 ∧ ‖(z:ℂ)‖ ≤ Y

@[simp] theorem mem_nonzeroDisc {Y : ℝ} {z : GaussianInt} :
    z ∈ nonzeroDisc Y ↔ z ≠ 0 ∧ ‖(z:ℂ)‖ ≤ Y := by
  rw [nonzeroDisc, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨box_of_norm h.2, h⟩⟩

theorem packs_one (Y : ℝ) (hY : 1 ≤ Y) : (Nat.card (Packs 1 Y) : ℝ) ≤ 9 * Y^2 := by
  let f : Packs 1 Y → ↥(box ⌊Y⌋₊) := fun p => ⟨p.val 0, box_of_norm (pack_norm p 0)⟩
  have hi : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    fin_cases i
    exact congrArg (fun t : ↥(box ⌊Y⌋₊) => t.val) h
  have hn := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥(box ⌊Y⌋₊)), Fintype.card_coe, box_card] at hn
  refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
  push_cast
  calc
    _ ≤ (3 * Y)^2 := pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (by linarith : 0 ≤ Y)]) 2
    _ = _ := by ring

theorem packs_step (j : ℕ) (Y : ℝ) :
    Nat.card (Packs (j+1) Y) ≤
      ∑ z ∈ nonzeroDisc Y, Nat.card (Packs j (Y / ‖(z:ℂ)‖)) := by
  let T := (z : ↥(nonzeroDisc Y)) × Packs j (Y / ‖(z.val:ℂ)‖)
  let f : Packs (j+1) Y → T := fun p => by
    obtain ⟨hn,hp⟩ := p.property
    rw [Fin.prod_univ_succ] at hn hp
    have h0 := left_ne_zero_of_mul hn
    refine ⟨⟨p.val 0, mem_nonzeroDisc.mpr ⟨h0, pack_norm p 0⟩⟩,
      ⟨fun i => p.val i.succ, right_ne_zero_of_mul hn, ?_⟩⟩
    rw [GaussianInt.toComplex_mul, norm_mul, mul_comm] at hp
    exact (le_div_iff₀ (zero_lt_one.trans_le (norm_one_le h0))).mpr hp
  have hi : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg (fun t : T => t.fst.val) h
    | succ i => exact congrArg (fun t : T => t.snd.val i) h
  have hm := Nat.card_le_card_of_injective f hi
  unfold T at hm
  rw [Nat.card_sigma] at hm
  exact hm.trans_eq (sum_coe_sort (nonzeroDisc Y) fun z => Nat.card (Packs j (Y / ‖(z:ℂ)‖)))

theorem pack_count {j : ℕ} (hj : 1 ≤ j) (Y : ℝ) (hY : 1 ≤ Y) :
    (Nat.card (Packs j Y) : ℝ) ≤ 9 * 16^(j-1) * Y^2 * log (2*Y)^(j-1) := by
  induction j generalizing Y with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simpa using packs_one Y hY
    | succ j =>
      let M := 9 * (16:ℝ)^j * Y^2 * log (2*Y)^j
      have hL := log_nonneg (by linarith : 1 ≤ 2 * Y)
      have hp : 0 ≤ M := by unfold M; positivity
      refine (Nat.cast_le (α := ℝ) |>.mpr (packs_step (j+1) Y)).trans ?_
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ z ∈ nonzeroDisc Y, M * (1 / ‖(z:ℂ)‖^2) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨h0,hz'⟩ := mem_nonzeroDisc.mp hz
          have ha := norm_one_le h0
          have h1 : 1 ≤ Y / ‖(z:ℂ)‖ := (one_le_div (by linarith : 0 < ‖(z:ℂ)‖)).mpr hz'
          have h2 := div_le_self (by linarith : 0 ≤ Y) ha
          have hlog := log_le_log (by linarith : 0 < 2 * (Y / ‖(z:ℂ)‖))
            (show 2 * (Y / ‖(z:ℂ)‖) ≤ 2 * Y by linarith)
          apply (ih (by omega) _ h1).trans
          rw [Nat.add_sub_cancel]
          refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (log_nonneg (by linarith : 1 ≤ 2 * (Y / ‖(z:ℂ)‖))) hlog j) (by positivity)).trans_eq ?_
          unfold M
          rw [div_pow]
          ring
        _ = M * ∑ z ∈ nonzeroDisc Y, 1 / ‖(z:ℂ)‖^2 := (mul_sum _ _ _).symm
        _ ≤ M * (16 * log (2*Y)) := mul_le_mul_of_nonneg_left
          (disc_harmonic hY fun _ h => (mem_nonzeroDisc.mp h).2) hp
        _ = _ := by
          unfold M
          rw [Nat.add_sub_cancel, pow_succ, pow_succ (log (2*Y))]
          ring

theorem sum_tau_le_packs (j : ℕ) (Y : ℝ) (s : Finset GaussianInt)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ ‖(z:ℂ)‖ ≤ Y) :
    ∑ z ∈ s, tau j z ≤ Nat.card (Packs j Y) := by
  let F (z : ↥s) := {u : Fin j → GaussianInt // ∏ i, u i = z.val}
  have : ∀ z, Finite (F z) := fun z => factor_finite j (hs z.val z.property).1
  let f : Sigma F → Packs j Y := fun p =>
    ⟨p.snd.val, by rw [p.snd.property]; exact hs p.fst.val p.fst.property⟩
  have hi : Function.Injective f := by
    rintro ⟨z,u⟩ ⟨w,v⟩ huv
    have h : u.val = v.val := congrArg (fun t : Packs j Y => t.val) huv
    have hzw : z = w := Subtype.ext (u.property.symm.trans (by rw [h, v.property]))
    subst w
    exact congrArg (Sigma.mk z) (Subtype.ext h)
  have hm := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma] at hm
  rw [← sum_coe_sort]
  exact hm

theorem tau_second (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y → ∀ s : Finset GaussianInt,
      (∀ z ∈ s, z ≠ 0 ∧ ‖(z:ℂ)‖ ≤ Y) →
      (∑ z ∈ s, (tau j z : ℝ)^2) ≤ C * Y^2 * Real.log (2*Y)^(j*j-1) := by
  refine ⟨9 * 16^(j*j-1), by positivity, ?_⟩
  intro Y hY s hs
  apply le_trans _ (pack_count (show 1 ≤ j*j by nlinarith) Y (by linarith))
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr (sum_tau_le_packs (j*j) Y s hs))
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro z hz
  rw [sq]
  exact_mod_cast tau_mul_le hj hj (hs z hz).1

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

def gapSq (p : GaussianInt × GaussianInt) : GaussianInt := p.1^2 - p.2^2

def pairsAt (s : Finset GaussianInt) (r : GaussianInt) : Finset (GaussianInt × GaussianInt) :=
  (s ×ˢ s).filter (fun p => gapSq p = r)

@[simp] theorem mem_pairsAt (s : Finset GaussianInt) (r : GaussianInt) (p : GaussianInt × GaussianInt) :
    p ∈ pairsAt s r ↔ (p.1 ∈ s ∧ p.2 ∈ s) ∧ gapSq p = r := by
  rw [pairsAt, mem_filter, mem_product]

theorem pairs_zero (s : Finset GaussianInt) : (pairsAt s 0).card ≤ 2 * s.card := by
  have h : pairsAt s 0 ⊆ (s.image fun x => (x,x)) ∪ (s.image fun x => (-x,x)) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨⟨_,hy⟩,he⟩ := (mem_pairsAt _ _ _).mp hp
    change x^2-y^2=0 at he
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at he
    rw [mem_union]
    rcases he with h | h
    · exact Or.inl (mem_image.mpr ⟨y,hy,by rw [h]⟩)
    · exact Or.inr (mem_image.mpr ⟨y,hy,by rw [h]⟩)
  rw [two_mul]
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem pairs_tau (s : Finset GaussianInt) {r : GaussianInt} (hr : r ≠ 0) :
    (pairsAt s r).card ≤ tau 2 r := by
  let F := {u : Fin 2 → GaussianInt // ∏ i, u i = r}
  have : Finite F := factor_finite 2 hr
  let f : ↥(pairsAt s r) → F := fun p =>
    ⟨![p.val.1-p.val.2, p.val.1+p.val.2], by
      refine Eq.trans ?_ ((mem_pairsAt _ _ _).mp p.property).2
      rw [Fin.prod_univ_two]
      change (p.val.1-p.val.2) * (p.val.1+p.val.2) = p.val.1^2 - p.val.2^2
      ring⟩
  have hi : Function.Injective f := by
    intro p q h
    have h1 : p.val.1 - p.val.2 = q.val.1 - q.val.2 := congrArg (fun v : F => v.val 0) h
    have h2 : p.val.1 + p.val.2 = q.val.1 + q.val.2 := congrArg (fun v : F => v.val 1) h
    apply Subtype.ext
    apply Prod.ext
    · apply mul_left_cancel₀ (two_ne_zero : (2:GaussianInt) ≠ 0)
      linear_combination h1 + h2
    · apply mul_left_cancel₀ (two_ne_zero : (2:GaussianInt) ≠ 0)
      linear_combination h2 - h1
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥(pairsAt s r)), Fintype.card_coe] at h
  exact h

theorem gapSq_bound {X : ℕ} {s : Finset GaussianInt} (hs : s ⊆ box X)
    {p : GaussianInt × GaussianInt} (hp : p ∈ s ×ˢ s) :
    ‖(gapSq p:ℂ)‖ ≤ 8 * (X:ℝ)^2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  rw [gapSq, GaussianInt.toComplex_sub, map_pow, map_pow]
  apply (norm_sub_le _ _).trans
  rw [norm_pow, norm_pow]
  have ha := pow_le_pow_left₀ (norm_nonneg _) (box_norm (hs h1)) 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) (box_norm (hs h2)) 2
  nlinarith

theorem box_card_le {X : ℕ} (hX : 1 ≤ (X:ℝ)) : ((box X).card : ℝ) ≤ 9 * (X:ℝ)^2 := by
  rw [box_card]
  push_cast
  nlinarith [pow_le_pow_left₀ (by positivity) (show 2*(X:ℝ)+1 ≤ 3 * X by linarith) 2]

def gapSet (s : Finset GaussianInt) : Finset GaussianInt := (s ×ˢ s).image gapSq

theorem gapSet_le {X : ℕ} {s : Finset GaussianInt} (hs : s ⊆ box X)
    {r : GaussianInt} (hr : r ∈ gapSet s) : ‖(r:ℂ)‖ ≤ 8 * (X:ℝ)^2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  exact gapSq_bound hs hp

theorem gap_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ log X → ∀ s : Finset GaussianInt, s ⊆ box X →
      ∑ r ∈ gapSet s, ((pairsAt s r).card : ℝ)^2 ≤ C * (X:ℝ)^4 * log X^3 := by
  obtain ⟨C,hC,ht⟩ := tau_second 2 (by decide)
  refine ⟨324 + C * 64 * 6^3, by positivity, ?_⟩
  intro X hL s hs
  have hX : 1 ≤ (X:ℝ) := by
    by_cases hx : X=0
    · norm_num [hx] at hL
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  have h0 : ((pairsAt s 0).card : ℝ) ≤ 18 * (X:ℝ)^2 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (pairs_zero s)
    push_cast at h
    linarith [(Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans (box_card_le hX)]
  have hl : log (2 * (8 * (X:ℝ)^2)) ≤ 6 * log X := by
    rw [show 2 * (8 * (X:ℝ)^2) = 2^4 * (X:ℝ)^2 by ring, log_mul (by norm_num) (by positivity),
        log_pow, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  let t := (gapSet s).erase 0
  have hτ := ht (8 * (X:ℝ)^2) (by nlinarith) t (fun r hr =>
    ⟨(mem_erase.mp hr).1, gapSet_le hs (mem_erase.mp hr).2⟩)
  have htail : ∑ r ∈ t, ((pairsAt s r).card : ℝ)^2 ≤
      C * (8 * (X:ℝ)^2)^2 * (6 * log X)^3 := by
    apply le_trans _ (hτ.trans ?_)
    · apply sum_le_sum
      intro r hr
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (pairs_tau s (mem_erase.mp hr).1)) _
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (log_nonneg (by nlinarith : 1 ≤ 2 * (8 * (X:ℝ)^2))) hl 3) (by positivity)
  have hsub : gapSet s ⊆ insert 0 t := by
    intro r hr
    by_cases e : r = 0
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨e,hr⟩))
  refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
  rw [sum_insert (show (0:GaussianInt) ∉ t from notMem_erase _ _)]
  apply (add_le_add (pow_le_pow_left₀ (by positivity) h0 2) htail).trans
  have hh : 1 ≤ log X ^ 3 := one_le_pow₀ hL
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 324 * (X:ℝ)^4 by positivity)]

end
end GaussianFive

end

section

namespace GaussianFive
open Real Filter Asymptotics
open scoped Classical
noncomputable section

theorem log_large (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem log_power_small (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * Real.log X^k ≤ (X:ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ) < 1 by norm_num)).const_mul_left C)
    |>.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (show (0:ℝ) < 1 by norm_num)] with X hx
  simp only [Function.comp_apply, Real.rpow_one, Real.rpow_natCast, one_mul, Real.norm_eq_abs,
    Nat.abs_cast] at hx
  exact (le_abs_self _).trans hx

theorem exp_close (t : ℝ) : ‖Complex.exp (Complex.I * (t:ℂ)) - 1‖ ≤ |t| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring)

theorem phase_close (α : ℂ) (x : GaussianInt) :
    ‖phase α x - 1‖ ≤ 8 * ‖α‖ * ‖(x:ℂ)‖ := by
  rw [phase]
  have ht := exp_close (2 * π * (α * (x:ℂ)).re)
  push_cast at ht
  rw [show 2 * (π:ℂ) * Complex.I * ((α * (x:ℂ)).re:ℂ) =
      Complex.I * (2 * (π:ℂ) * ((α * (x:ℂ)).re:ℂ)) by ring]
  apply ht.trans
  rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity), mul_assoc (8:ℝ)]
  apply mul_le_mul (by linarith [Real.pi_lt_four]) _ (by positivity) (by norm_num)
  rw [← norm_mul]
  exact Complex.abs_re_le_norm _

theorem phase_lipschitz (α : ℂ) (x y : GaussianInt) :
    ‖phase α x - phase α y‖ ≤ 8 * ‖α‖ * ‖((x-y:GaussianInt):ℂ)‖ := by
  have he : phase α x - phase α y = (phase α (x-y) - 1) * phase α y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one]
  exact phase_close _ _

end
end GaussianFive

end

section

namespace GaussianFive
open Real Filter
open scoped Classical
noncomputable section

def smallX (X : ℕ) := ⌊(X:ℝ) / log X^10⌋₊

theorem smallX_grows : Tendsto smallX atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [log_power_small (n:ℝ) 10, log_large 1] with X hx hL
  exact Nat.le_floor ((le_div_iff₀ (by positivity : 0 < log X^10)).mpr hx)

theorem smallX_props : ∀ᶠ X : ℕ in atTop, 1 ≤ (smallX X:ℝ) ∧ smallX X ≤ X ∧
    (X:ℝ) ≤ 2 * smallX X * log X^10 ∧ (smallX X:ℝ) * log X^10 ≤ X ∧
    log X ≤ log (smallX X)^2 := by
  filter_upwards [log_power_small 4 20, log_large 1, smallX_grows.eventually (log_large 2),
    smallX_grows.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1:ℕ)]
    with X hp hL hy hy1 hx
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hY : 1 ≤ (smallX X:ℝ) := by exact_mod_cast hy1
  have ht : 1 ≤ log X^10 := one_le_pow₀ hL
  have hu : (smallX X:ℝ) * log X^10 ≤ X :=
    (le_div_iff₀ (by positivity : 0 < log X^10)).mp (Nat.floor_le (by positivity))
  have hl : (X:ℝ) ≤ 2 * smallX X * log X^10 := by
    apply (div_le_iff₀ (by positivity : 0 < log X^10)).mp
    have hf : (X:ℝ) / log X^10 < (smallX X:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hh : (smallX X:ℝ) ≤ X := (le_mul_of_one_le_right (by positivity) ht).trans hu
  have hs : (X:ℝ) ≤ (smallX X:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < (X:ℝ))
    rw [← sq]
    apply (pow_le_pow_left₀ (by positivity) hl 2).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (sq_nonneg (smallX X:ℝ)))
    exact le_of_eq (by ring)
  refine ⟨hY,Nat.cast_le.mp hh,hl,hu,?_⟩
  have he := log_le_log (by positivity : 0 < (X:ℝ)) hs
  rw [log_pow] at he
  push_cast at he
  nlinarith

end
end GaussianFive

end
