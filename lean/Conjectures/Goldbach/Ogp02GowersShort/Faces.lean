import Conjectures.Goldbach.Ogp02GowersShort.Lines
import Conjectures.Goldbach.Ogp02GowersShort.Cubes

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G]

def delta (d : G) (f : G → ℂ) (x : G) := f x * star (f (x+d))

def full : (s : ℕ) → (G → ℂ) → G → (Fin s → G) → ℂ
  | 0, f, x, _ => f x
  | s+1, f, x, h =>
      full s f x (Fin.tail h) * star (full s f (x+h 0) (Fin.tail h))

def face : (s : ℕ) → (G → ℂ) → G → (Fin s → G) → ℂ
  | 0, _, _, _ => 1
  | s+1, f, x, h =>
      face s f x (Fin.tail h) * star (full s f (x+h 0) (Fin.tail h))

def dual [Fintype G] (s : ℕ) (f : G → ℂ) (x : G) := 𝔼 h, face s f x h

def cube [Fintype G] (s : ℕ) (f : G → ℂ) := 𝔼 x, 𝔼 h, full s f x h

theorem face_full (s : ℕ) (f : G → ℂ) (x : G) (h : Fin s → G) :
    full s f x h = f x * face s f x h := by
  induction s with
  | zero => simp [full,face]
  | succ s ih => rw [full,face,ih,mul_assoc]

theorem delta_one {f : G → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) (t x : G) :
    ‖delta t f x‖ ≤ 1 := bound_mul (h x) (by rw [norm_star]; exact h _)

theorem full_one {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) (x : G) (h : Fin s → G) :
    ‖full s f x h‖ ≤ 1 := by
  induction s generalizing x with
  | zero => exact hf x
  | succ s ih =>
    rw [full]
    apply bound_mul (ih _ _)
    rw [norm_star]
    exact ih _ _

theorem face_one {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) (x : G) (h : Fin s → G) :
    ‖face s f x h‖ ≤ 1 := by
  induction s with
  | zero => simp [face]
  | succ s ih =>
    rw [face]
    apply bound_mul (ih _)
    rw [norm_star]
    exact full_one hf _ _ _

theorem dual_one [Fintype G] {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) (x : G) :
    ‖dual s f x‖ ≤ 1 := av_one fun _ _ => face_one hf _ _ _

theorem full_delta (s : ℕ) (d : G) (f : G → ℂ) (x : G) (h : Fin s → G) :
    full s (delta d f) x h = full s f x h * star (full s f (x+d) h) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [full,ih,star_mul',star_star]
    rw [add_right_comm x (h 0) d]
    ring

theorem face_delta (s : ℕ) (d : G) (f : G → ℂ) (x : G) (h : Fin s → G) :
    face s (delta d f) x h = face s f x h * star (face s f (x+d) h) := by
  induction s generalizing x with
  | zero => simp [face]
  | succ s ih =>
    simp only [face,ih,full_delta,star_mul',star_star]
    rw [add_right_comm x (h 0) d]
    ring

theorem full_cons (s : ℕ) (d : G) (f : G → ℂ) (x : G) (h : Fin s → G) :
    full (s+1) f x (Fin.cons d h) = full s (delta d f) x h := by
  simp only [full,Fin.tail_cons,Fin.cons_zero,full_delta]

theorem factor_cons {s : ℕ} (f : G → ℂ) (x d : G) (h : Fin s → G) (b : Bool)
    (ε : Fin s → Bool) :
    factor f x (Fin.cons d h) (Fin.cons b ε) =
      if b then star (factor f (x+d) h ε) else factor f x h ε := by
  have he : (support (Fin.cons b ε)).card = (if b then 1 else 0) + (support ε).card := by
    simp only [support,card_filter]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  have hv : vertex x (Fin.cons d h) (Fin.cons b ε) = vertex (x+if b then d else 0) h ε := by
    unfold vertex
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,add_assoc]
  simp only [factor,he,hv]
  cases b with
  | false => simp
  | true =>
    simp only [ite_true]
    by_cases ht : Odd (support ε).card
    · have hh : ¬ Odd (1+(support ε).card) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      simp [ht,hh]
    · have hh : Odd (1+(support ε).card) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      simp [ht,hh]

theorem full_eq (s : ℕ) (f : G → ℂ) (x : G) (h : Fin s → G) :
    full s f x h = ∏ ε, factor f x h ε := by
  induction s generalizing x with
  | zero =>
    simp [full,factor,support,vertex]
  | succ s ih =>
    obtain ⟨d,v,rfl⟩ : ∃ (d : G) (v : Fin s → G), h = Fin.cons d v :=
      ⟨_,_,(Fin.cons_self_tail h).symm⟩
    rw [← (Fin.consEquiv (fun _ : Fin (s+1) => Bool)).prod_comp,Fintype.prod_prod_type,
      Fintype.prod_bool]
    simp only [full,Fin.consEquiv_apply,Fin.cons_zero,Fin.tail_cons,factor_cons,
      Bool.false_eq_true,ite_false,ite_true,ih,star_prod]
    exact mul_comm _ _

theorem Lines.translate {l : ℕ} {V : ℕ → G → ℂ} (h : Lines G l V) (d : G) :
    Lines G l (fun a x => V a (x+d)) := by
  induction h with
  | nil => exact Lines.nil
  | cons t g hg _ ih =>
    simp_rw [add_right_comm _ d (_ • t)]
    exact Lines.cons t (fun x => g (x+d)) (fun _ => hg _) ih

theorem Lines.delta {l : ℕ} {V : ℕ → G → ℂ} (h : Lines G l V) (d : G) :
    Lines G (2*l) (fun a => High.delta d (V a)) := by
  rw [two_mul]
  exact h.mul (h.translate d).conj

theorem Lines.dilated {l : ℕ} {V : ℕ → G → ℂ} (h : Lines G l V) (d : G) :
    Lines G (2*l) (fun a => High.delta (a • d) (V a)) := by
  rw [two_mul]
  exact h.mul (h.add_step d).conj

theorem Lines.derive {l : ℕ} {V : ℕ → G → ℂ} (h : Lines G l V) (s : ℕ) (v : Fin s → G) :
    Lines G (2^s*l) (fun a x => full s (V a) x v) := by
  induction s with
  | zero => simpa [full]
  | succ s ih =>
    rw [pow_succ',mul_assoc]
    exact (ih (Fin.tail v)).delta (v 0)

theorem Lines.constant {f : G → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) :
    Lines G 1 (fun _ => f) := by
  simpa using Lines.cons (0:G) f h Lines.nil

variable [Fintype G]

omit [AddCommGroup G] in
theorem av_cons {s : ℕ} (F : (Fin (s+1) → G) → ℂ) :
    (𝔼 h, F h) = 𝔼 d : G, 𝔼 v : Fin s → G, F (Fin.cons d v) := by
  let e := Fin.consEquiv (fun _ : Fin (s+1) => G)
  rw [← Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl),avg_prod]
  rfl

theorem dual_step (s : ℕ) (f : G → ℂ) (x : G) :
    dual (s+1) f x = 𝔼 h, face s f x h * star (𝔼 y, full s f y h) := by
  rw [dual,av_cons,expect_comm]
  refine expect_congr rfl ?_
  intro h _
  simp only [face,Fin.tail_cons,Fin.cons_zero]
  rw [← mul_expect,← star_av]
  congr 2
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

theorem cube_dual (s : ℕ) (f : G → ℂ) :
    cube s f = 𝔼 x, f x * dual s f x := by
  simp only [cube,dual,mul_expect]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => face_full ..

theorem cube_delta (s : ℕ) (f : G → ℂ) :
    cube (s+1) f = 𝔼 y, cube s (delta y f) := by
  unfold cube
  rw [expect_comm (univ : Finset G) (univ : Finset G)
    (fun y x => 𝔼 h, full s (delta y f) x h)]
  refine expect_congr rfl (fun x _ => ?_)
  rw [av_cons]
  simp only [full_cons]

theorem cube_real (s : ℕ) (f : G → ℂ) :
    cube (s+1) f = ((𝔼 h, ‖𝔼 y, full s f y h‖^2 : ℝ) : ℂ) := by
  rw [cube_dual,Complex.ofReal_expect]
  simp only [dual_step,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl (fun h _ => ?_)
  simp only [square,expect_mul,face_full,mul_assoc]

theorem cube_norm (s : ℕ) (f : G → ℂ) : (‖cube (s+1) f‖:ℂ) = cube (s+1) f := by
  rw [cube_real,Complex.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)]

theorem cube_norm_delta {s : ℕ} (hs : 1 ≤ s) (f : G → ℂ) :
    ‖cube (s+1) f‖ = 𝔼 y, ‖cube s (delta y f)‖ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  apply Complex.ofReal_injective
  rw [cube_norm,cube_delta,Complex.ofReal_expect]
  simp only [cube_norm]

theorem cube_ratio {N : ℕ} [NeZero N] (s : ℕ) (g : ZMod N → ℂ) :
    cube s g = cyclicTotal s g / (N:ℂ)^(s+1) := by
  simp only [cube,expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,full_eq,Nat.cast_pow,← sum_div,div_div,pow_succ,cyclicTotal]

end OGPWindow.High
