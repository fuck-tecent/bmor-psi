import Conjectures.Goldbach.Ogp02GowersLong.Geometry
import Conjectures.Goldbach.Ogp02GowersLong.Window
import Conjectures.Goldbach.Ogp02GowersLong.Frequencies
import Conjectures.Goldbach.Ogp02GowersLong.Linear

noncomputable section
namespace OGPLongProof.High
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

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

def mark (A a : ℕ) : Prop := a.Prime ∧ A ≤ a ∧ a < 2*A

def meanA (A : ℕ) (F : ℕ → ℝ) := 𝔼 a ∈ range (2*A), (if mark A a then F a else 0)

theorem meanA_mono {A : ℕ} {F G : ℕ → ℝ} (h : ∀ a, mark A a → F a ≤ G a) :
    meanA A F ≤ meanA A G := by
  refine expect_le_expect fun a _ => ?_
  split
  · exact h _ (by assumption)
  · exact le_rfl

theorem meanA_nonneg {A : ℕ} {F : ℕ → ℝ} (h : ∀ a, 0 ≤ F a) :
    0 ≤ meanA A F := by
  apply expect_nonneg
  intro i _
  split
  · exact h _
  · exact le_rfl

theorem meanA_le {A : ℕ} {F : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, mark A a → F a ≤ c) : meanA A F ≤ c := by
  by_cases hA : A = 0
  · simpa [meanA,hA] using hc
  refine expect_le (nonempty_range_iff.mpr (by omega)) (fun i _ => ?_)
  split
  · exact h _ (by assumption)
  · exact hc

theorem meanA_sq (A : ℕ) (F : ℕ → ℝ) :
    (meanA A F)^2 ≤ meanA A (fun a => (F a)^2) := by
  refine (sq_av _ _).trans (expect_le_expect fun a _ => ?_)
  split <;> simp

theorem meanA_comm {I : Type} (A : ℕ) (S : Finset I) (f : ℕ → I → ℝ) :
    meanA A (fun a => 𝔼 i ∈ S, f a i) = 𝔼 i ∈ S, meanA A (fun a => f a i) := by
  unfold meanA
  rw [expect_comm S]
  refine expect_congr rfl (fun a _ => ?_)
  by_cases h : mark A a <;> simp [h]

theorem meanA_mul (A : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    meanA A (fun a => c * f a) = c * meanA A f := by
  rw [meanA,meanA,mul_expect]
  refine expect_congr rfl (fun a _ => ?_)
  split <;> simp

theorem meanA_add (A : ℕ) (f g : ℕ → ℝ) :
    meanA A (fun a => f a + g a) = meanA A f + meanA A g := by
  rw [meanA,meanA,meanA,← expect_add_distrib]
  refine expect_congr rfl (fun a _ => ?_)
  split <;> simp

def nextB (B : ℕ) (β : ℕ → ℂ) (r b : ℕ) : ℂ :=
  if B ≤ b+r ∧ b+r < 2*B then β b * star (β (b+r-B)) else 0

theorem nextB_one {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (B r b : ℕ) :
    ‖nextB B β r b‖ ≤ 1 := by
  unfold nextB
  split
  · exact bound_mul (hb _) (by rw [norm_star]; exact hb _)
  · simp

theorem recast {B b : ℕ} (hb : b < B) (f : ℕ → ℂ) :
    (𝔼 b' ∈ range B, f b') =
    2 * 𝔼 r ∈ range (2*B), (if B ≤ b+r ∧ b+r < 2*B then f (b+r-B) else 0) := by
  have he : (∑ b' ∈ range B, f b') =
      ∑ r ∈ (range (2*B)).filter (fun r => B ≤ b+r ∧ b+r < 2*B), f (b+r-B) := by
    refine sum_bij' (fun i _ => i+B-b) (fun j _ => b+j-B) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range,mem_filter] at *; omega
    · intro i hi; simp only [mem_range,mem_filter] at *; omega
    · intro i hi; simp only [mem_range] at *; omega
    · intro i hi; simp only [mem_range,mem_filter] at *; omega
    · intro i hi; congr 1; omega
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_range,← sum_filter,he,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

variable {N : ℕ} [NeZero N]

def stepB (N B r : ℕ) : ZMod N := (r:ZMod N) - B

def innerBi (B s a : ℕ) (f : ZMod N → ℂ) (β : ℕ → ℂ) :=
  𝔼 b ∈ range B, β b * dual s f (a*b)

def bi (A B s : ℕ) (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ) :=
  meanA A fun a => ‖innerBi B s a (V a) β‖

theorem inner_step (B s a : ℕ) {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (β : ℕ → ℂ) :
    ‖innerBi B (s+1) a f β‖^2 ≤
      2 * 𝔼 r ∈ range (2*B), ‖innerBi B s a (delta (a • stepB N B r) f) (nextB B β r)‖ := by
  let T := range B
  let X := (univ : Finset (Fin s → ZMod N))
  let c := fun h : Fin s → ZMod N => star (𝔼 y, full s f y h)
  let F := fun b : ℕ => fun h : Fin s → ZMod N => β b * face s f (a*b) h
  have he (b : ℕ) : β b * dual (s+1) f (a*b) = 𝔼 h ∈ X, c h * F b h := by
    rw [dual_step,mul_expect]
    exact expect_congr rfl fun h _ => by unfold F c; ring
  have h₁ : ‖innerBi B (s+1) a f β‖^2 ≤ 𝔼 h ∈ X, ‖𝔼 b ∈ T, F b h‖^2 := by
    unfold innerBi
    simp_rw [he]
    rw [expect_comm]
    simp_rw [← mul_expect]
    refine cs_weight X _ c (fun h _ => ?_)
    rw [show c h = _ from rfl]
    unfold c
    rw [norm_star]
    exact av_one fun _ _ => full_one hf _ _ _
  let H := fun b b' : ℕ => β b * star (β b') *
    dual s (delta ((a:ZMod N)*(b'-b : ZMod N)) f) (a*b)
  have h₂ (b b' : ℕ) : (𝔼 h ∈ X, F b h * star (F b' h)) = H b b' := by
    unfold H dual
    rw [mul_expect]
    refine expect_congr rfl (fun h _ => ?_)
    unfold F
    rw [face_delta,show (a:ZMod N)*b + a*(b'-b : ZMod N) = a*b' by ring,star_mul]
    ring
  have h₃ : ((𝔼 h ∈ X, ‖𝔼 b ∈ T, F b h‖^2 : ℝ):ℂ) = 𝔼 b ∈ T, 𝔼 b' ∈ T, H b b' := by
    rw [Complex.ofReal_expect]
    simp_rw [expand_sq]
    rw [expect_comm]
    refine expect_congr rfl (fun b _ => ?_)
    rw [expect_comm]
    simp_rw [h₂]
  let I := fun r b : ℕ => nextB B β r b * dual s (delta (a • stepB N B r) f) (a*b)
  have h₄ (b) (hb : b ∈ T) : (𝔼 b' ∈ T, H b b') = 2 * 𝔼 r ∈ range (2*B), I r b := by
    rw [recast (mem_range.mp hb)]
    congr 1
    refine expect_congr rfl (fun r _ => ?_)
    unfold I nextB
    split
    · rename_i h
      unfold H stepB
      rw [Nat.cast_sub h.1,Nat.cast_add,nsmul_eq_mul]
      rw [show (b:ZMod N)+r-B-b = r-B by ring]
    · rw [zero_mul]
  refine h₁.trans ?_
  rw [← Complex.norm_of_nonneg (expect_nonneg (fun _ _ => sq_nonneg _)),h₃,
    expect_congr rfl h₄,← mul_expect,expect_comm,norm_mul]
  have ht : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [ht]
  exact mul_le_mul_of_nonneg_left (tri _ _) (by norm_num)

theorem bi_step (A B s : ℕ) {V : ℕ → ZMod N → ℂ} (hf : ∀ a x, ‖V a x‖ ≤ 1) (β : ℕ → ℂ) :
    (bi A B (s+1) V β)^2 ≤ 2 * 𝔼 r ∈ range (2*B),
      bi A B s (fun a => delta (a • stepB N B r) (V a)) (nextB B β r) := by
  refine (meanA_sq A _).trans ?_
  unfold bi
  rw [← meanA_comm,← meanA_mul]
  exact meanA_mono (fun a _ => inner_step B s a (hf a) β)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

theorem av_sum {I J : Type} (S : Finset I) (T : Finset J) (f : I → J → ℂ) :
    (𝔼 i ∈ S, ∑ j ∈ T, f i j) = ∑ j ∈ T, 𝔼 i ∈ S, f i j := by
  simp only [expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

def coeff (f : ZMod N → ℂ) (k : ZMod N) : ℂ := 𝔼 x, f x * character k x

theorem coeff_bound {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (k : ZMod N) :
    ‖coeff f k‖ ≤ 1 := av_one (fun x _ => bound_mul (hf x) (character_norm k x).le)

theorem coeff_dft (f : ZMod N → ℂ) (k : ZMod N) :
    coeff f k = ZMod.dft f (-k) / (N:ℂ) := by
  rw [coeff,expect_eq_sum_div_card,card_univ,ZMod.card,ZMod.dft_apply]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_neg,neg_neg,mul_comm x,character,smul_eq_mul,mul_comm (f x)]

theorem coeff_inv (f : ZMod N → ℂ) (x : ZMod N) :
    f x = ∑ k, coeff f k * star (character k x) := by
  have hh := congrFun (ZMod.dft_dft f) (-x)
  have hn : (N:ℂ) ≠ 0 := NeZero.ne _
  rw [ZMod.dft_apply] at hh
  simp only [neg_neg,smul_eq_mul] at hh
  symm
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
  simp only [coeff_dft,Equiv.neg_apply,neg_neg,character,neg_mul,Complex.star_def,
    ← AddChar.map_neg_eq_conj,div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff hn,mul_comm (f x),← hh]
  exact sum_congr rfl (fun i _ => by rw [mul_neg,neg_neg,mul_comm])

theorem coeff_parseval {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ k, ‖coeff f k‖^2 ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
  simp only [coeff_dft,Equiv.neg_apply,neg_neg,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [parseval,div_le_iff₀ (by positivity),one_mul,sq]
  apply mul_le_mul_of_nonneg_left _ hn.le
  calc
    _ ≤ ∑ _x : ZMod N, (1:ℝ) :=
      sum_le_sum fun x _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = _ := by simp [ZMod.card]

theorem dual_two_avg (f : ZMod N → ℂ) (x : ZMod N) :
    dual 2 f x = 𝔼 u, 𝔼 v, star (f u) * star (f v) * f (u+v-x) := by
  rw [show 2 = 1+1 from rfl,dual_step]
  let e : ZMod N ≃ (Fin 1 → ZMod N) :=
    { toFun := fun h _ => h-x
      invFun := fun h => x + h 0
      left_inv := fun h => by simp
      right_inv := fun h => by funext i; fin_cases i; simp }
  symm
  refine Fintype.expect_equiv e _ _ (fun u => ?_)
  simp only [e,face,full,one_mul,star_av,mul_expect,star_mul',star_star]
  refine expect_congr rfl (fun v _ => ?_)
  change _ = star (f (x+(u-x))) * (star (f v) * f (v+(u-x)))
  rw [show x+(u-x) = u by abel,show v+(u-x) = u+v-x by abel,mul_assoc]

theorem dual_two_dft (f : ZMod N → ℂ) (x : ZMod N) :
    dual 2 f x = ∑ k, (star (coeff f k) * star (coeff f k) * coeff f k) * character k x := by
  rw [dual_two_avg]
  have h (u v : ZMod N) : star (f u) * star (f v) * f (u+v-x) =
      ∑ k, (star (f u * character k u) * star (f v * character k v) * coeff f k) *
        character k x := by
    rw [coeff_inv f (u+v-x),mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    have hg : character k (u+v-x) =
        character k u * character k v * star (character k x) := by
      rw [sub_eq_add_neg,character_add,character_add]
      simp only [character,mul_neg,AddChar.map_neg_eq_conj,Complex.star_def]
    rw [hg]
    simp only [star_mul',star_star]
    ring
  simp_rw [h,av_sum]
  refine sum_congr rfl (fun k _ => ?_)
  simp_rw [← expect_mul,← mul_expect]
  rw [← star_av,← expect_mul,← star_av]
  rfl

def spec (B : ℕ) (β : ℕ → ℂ) (t : ZMod N) : ℂ :=
  𝔼 b ∈ range B, β b * character t b

theorem spec_one (B : ℕ) {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (k : ZMod N) :
    ‖spec B β k‖ ≤ 1 :=
  av_one (fun b _ => bound_mul (hb b) (character_norm k b).le)

theorem bi_coeff (B a : ℕ) {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (β : ℕ → ℂ) :
    ∃ k : ZMod N, ‖innerBi B 2 a f β‖ ≤ ‖coeff f k‖ * ‖spec B β ((a:ZMod N)*k)‖ := by
  let S := fun k : ZMod N => ‖coeff f k‖ * ‖spec B β ((a:ZMod N)*k)‖
  obtain ⟨k,_,hk⟩ := exists_max_image univ S univ_nonempty
  let c := fun j => star (coeff f j) * star (coeff f j) * coeff f j
  have he : innerBi B 2 a f β = ∑ j, c j * spec B β ((a:ZMod N)*j) := by
    unfold innerBi
    simp_rw [dual_two_dft,mul_sum,av_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [spec,mul_expect]
    refine expect_congr rfl (fun b _ => ?_)
    rw [character,character,show j*((a:ZMod N)*b) = (a:ZMod N)*j*b by ring]
    unfold c
    ring
  refine ⟨k,?_⟩
  rw [he]
  calc
    _ ≤ ∑ j, ‖c j * spec B β ((a:ZMod N)*j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖coeff f j‖^2 * S k := by
      refine sum_le_sum (fun j hj => ?_)
      refine le_trans (b:=‖coeff f j‖^2 * S j) (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (hk j hj) (sq_nonneg _))
      simp only [c,S,norm_mul,norm_star]
      ring
    _ ≤ S k := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by unfold S; positivity) (coeff_parseval hf)

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

open OGPLongProof.Arc

theorem phase_conj (t : ℝ) : addPhase (-t) = star (addPhase t) := by
  simp only [addPhase,Complex.star_def,← Complex.exp_conj,Complex.ofReal_neg,
    mul_neg,neg_mul,map_mul,Complex.conj_ofReal,Complex.conj_I]

theorem phase_nat_pow (t : ℝ) (b : ℕ) : addPhase (t*b) = (addPhase t)^b := by
  induction b with
  | zero => simp [addPhase]
  | succ b ih => rw [Nat.cast_succ,mul_add,mul_one,phase_add,ih,pow_succ]

theorem round_phase (t : ℝ) :
    4*|t - round t| ≤ ‖addPhase t - 1‖ := by
  let u := t - round t
  have hx : addPhase t = addPhase u := by
    have he : t = u + round t := (sub_add_cancel t _).symm
    exact (congrArg addPhase he).trans (by rw [phase_add,phase_int,mul_one])
  have hur : |u| ≤ 1/2 := abs_sub_round t
  have hp := Real.pi_pos
  have hπ : |Real.pi * u| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hur hp.le]
  have hs := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [hx,addPhase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * u / 2 = Real.pi*u by ring]
  change 4*|u| ≤ _
  linarith

theorem geom_near {B : ℕ} {D t : ℝ} (hb : 0 < B) (hd : 0 < D)
    (h : 1/D ≤ ‖𝔼 b ∈ range B, addPhase (t*b)‖) :
    near t (D/B) := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  let S := ∑ b ∈ range B, (addPhase t)^b
  have hu : ‖S‖ * ‖addPhase t - 1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold S
    rw [geom_sum_mul]
    simpa [norm_pow,phase_norm,one_add_one_eq_two] using norm_sub_le ((addPhase t)^B) (1:ℂ)
  simp only [phase_nat_pow,expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast] at h
  have hh : (B:ℝ)/D ≤ ‖S‖ := by
    rw [le_div_iff₀ hB] at h
    simpa only [S,one_div,mul_comm (D⁻¹),← div_eq_mul_inv] using h
  have hhi : (B:ℝ)/D * (4*|t-round t|) ≤ 2 :=
    (mul_le_mul hh (round_phase t) (by positivity) (norm_nonneg S)).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hhi
  exact ⟨round t,by rw [le_div_iff₀ hB]; linarith⟩

theorem near_multiple {t e : ℝ} (h : near t e) (n : ℕ) :
    ‖addPhase (t*n)-1‖ ≤ 16 * e * n := by
  obtain ⟨p,hp⟩ := h
  have hh := phase_diff ((p*n:ℤ):ℝ) ((t-(p:ℝ))*n)
  rw [phase_int,Int.cast_mul,Int.cast_natCast,
    show (p:ℝ)*n + (t-p)*n = t*n by ring,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hh
  refine hh.trans ?_
  rw [← mul_assoc]
  gcongr

variable {N : ℕ} [NeZero N]

theorem character_rep (k : ZMod N) (n : ℕ) :
    character k n = addPhase (fraction k * n) := by
  have h : k*n = (((k.val:ℤ) * n:ℤ) : ZMod N) := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [character,h,ZMod.stdAddChar_coe,addPhase,fraction]
  congr 1
  push_cast
  ring

theorem dilate_rep (k : ZMod N) (a b : ℕ) :
    character ((a:ZMod N)*k) b = addPhase (a * fraction k * b) := by
  have h := character_rep k (a*b)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  rw [show (a:ℝ) * fraction k * b = fraction k * (a*b) by ring,← h]
  unfold character
  ring_nf

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

open OGPLongProof.Arc

variable {N : ℕ} [NeZero N]

theorem common_test {A B : ℕ} {D : ℝ} {V : ℕ → ZMod N → ℂ}
    (hA : 0 < A) (hV : ∀ a x, ‖V a x‖ ≤ 1) (hD : 0 < D)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (h : 1/D ≤ bi A B 2 V β) :
    ∃ (k : ℕ → ZMod N) (ψ : ℝ),
      (1/D)^2 ≤ meanA A (fun a => ‖coeff (V a) (k a)‖ *
        ‖𝔼 b ∈ range B, addPhase ((a*fraction (k a)-ψ)*b)‖) := by
  choose k hk using fun a => bi_coeff B a (hV a) β
  let c := fun a => if mark A a then coeff (V a) (k a) else 0
  let F := fun a => c a * spec B β ((a:ZMod N)*k a)
  let S := range (2*A)
  obtain ⟨u,hu,he⟩ := abs_mean S F
  have h₀ : 1/D ≤ 𝔼 a ∈ S, ‖F a‖ := by
    refine h.trans (expect_le_expect ?_)
    intro a _
    by_cases hm : mark A a
    · simpa only [F,c,ite_eq_left hm,norm_mul] using hk a
    · simp [F,c,hm]
  let v := fun a => u a * c a
  have hv (a : ℕ) : ‖v a‖ ≤ 1 := by
    refine bound_mul (hu _) ?_
    unfold c
    split
    · exact coeff_bound (hV _) _
    · simp
  let w := fun a b : ℕ => v a * addPhase (a*fraction (k a)*b)
  have h₁ : 1/D ≤ ‖𝔼 a ∈ S, 𝔼 b ∈ range B, β b * w a b‖ := by
    refine h₀.trans (le_of_eq (he.trans ?_))
    congr 1
    refine expect_congr rfl (fun a _ => ?_)
    unfold F spec
    rw [mul_expect,mul_expect]
    exact expect_congr rfl (fun b _ => by rw [dilate_rep]; unfold w v; ring)
  have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1/D) h₁ 2).trans
    (av_pair (range B) S β w (fun _ _ => hb _))
  rw [expect_comm] at hp
  obtain ⟨a₀,_,hz⟩ := exists_le_of_le_expect (nonempty_range_iff.mpr (by omega : 2*A ≠ 0)) hp
  let ψ := (a₀:ℝ)*fraction (k a₀)
  refine ⟨k,ψ,hz.trans (expect_le_expect ?_)⟩
  intro a _
  have hw (b : ℕ) : w a b * star (w a₀ b) =
      v a * star (v a₀) * addPhase ((a*fraction (k a)-ψ)*b) := by
    unfold w ψ
    rw [sub_mul,sub_eq_add_neg,phase_add,phase_conj,star_mul]
    ring
  simp_rw [hw]
  rw [← mul_expect,norm_mul,norm_mul,norm_star]
  by_cases hm : mark A a
  · rw [ite_eq_left hm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_of_le_one_right (norm_nonneg _) (hv a₀)).trans ?_
    unfold v c
    rw [ite_eq_left hm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu a)
  · simp [hm,v,c]

theorem select_test {A B : ℕ} {D : ℝ} {V : ℕ → ZMod N → ℂ}
    (hA : 0 < A) (hB : 0 < B) (hV : ∀ a x, ‖V a x‖ ≤ 1) (hD : 0 < D)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (h : 1/D ≤ bi A B 2 V β) :
    ∃ (k : ℕ → ZMod N) (ψ : ℝ) (P : ℕ → Prop) (j : ℕ → ℤ),
      (∀ a, P a → mark A a) ∧
      (∀ a, P a → 1/(4*D^2) ≤ ‖coeff (V a) (k a)‖) ∧
      (∀ a, P a → |fraction (k a) - ((j a:ℝ)/a + ψ*recip a)| ≤ 4*D^2/(A*B:ℝ)) ∧
      1/(4*D^2) ≤ size A (fun a x => V a x * wave P k a x) := by
  obtain ⟨k,ψ,h₀⟩ := common_test hA hV hD hb h
  let R := 4*D^2
  let c := fun a => ‖coeff (V a) (k a)‖
  let g := fun a : ℕ => ‖𝔼 b ∈ range B, addPhase ((a*fraction (k a)-ψ)*b)‖
  let P := fun a => mark A a ∧ 1/R ≤ c a ∧ 1/R ≤ g a
  have hp : 0 < R := by unfold R; positivity
  have h₁ (a) (ha : P a) : near (a*fraction (k a)-ψ) (R/B) :=
    geom_near hB hp ha.2.2
  choose! j hj using h₁
  refine ⟨k,ψ,P,j,(fun _ ha => ha.1),(fun _ ha => ha.2.1),?_,?_⟩
  · intro a ha
    have ha₀ : (0:ℝ) < a := by exact_mod_cast ha.1.1.pos
    have h₂ : 0 < (A:ℝ) := by exact_mod_cast hA
    have h₃ : (A:ℝ) ≤ a := by exact_mod_cast ha.1.2.1
    have eq : fraction (k a) - ((j a:ℝ)/a + ψ*recip a) =
        ((a:ℝ)*fraction (k a) - ψ - j a) / a := by unfold recip; field_simp; ring
    rw [eq,abs_div,abs_of_pos ha₀]
    refine (div_le_div_of_nonneg_right (hj a ha) ha₀.le).trans ?_
    rw [div_div,mul_comm (B:ℝ) (a:ℝ)]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by gcongr)
  · let W := fun a x => V a x * wave P k a x
    have hpiece (a) : (if mark A a then c a * g a else 0) ≤ ‖𝔼 x, W a x‖ + 1/R := by
      have hg : g a ≤ 1 := av_one (fun _ _ => (phase_norm _).le)
      have hc : c a ≤ 1 := coeff_bound (hV a) _
      have hp₁ : 0 ≤ 1/R := by positivity
      by_cases hm : mark A a
      · rw [ite_eq_left hm]
        by_cases hP : P a
        · have hv : ‖𝔼 x, W a x‖ = c a := by simp only [W,wave,ite_eq_left hP,c,coeff]
          rw [hv]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hg) (le_add_of_nonneg_right hp₁)
        have hcg : c a * g a ≤ 1/R := by
          by_cases hca : 1/R ≤ c a
          · have hga : g a < 1/R := lt_of_not_ge (fun hh => hP ⟨hm,hca,hh⟩)
            exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hga.le
          · exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (le_of_not_ge hca)
        exact hcg.trans (le_add_of_nonneg_left (norm_nonneg _))
      · rw [ite_eq_right hm]
        positivity
    have he : (1/D)^2 ≤ size A W + 1/R := by
      refine h₀.trans ((expect_le_expect (s:=range (2*A)) (fun i _ => hpiece i)).trans ?_)
      rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega : 2*A ≠ 0))]
      exact le_rfl
    have hid : (1/D)^2 = 4*(1/R) := by unfold R; field_simp
    change 1/R ≤ size A W
    linarith [show 0 ≤ 1/R by positivity]

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def smooth (H q : ℕ) (g : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 t ∈ range H, g (x + q*t)

def energy (H q : ℕ) (g : ZMod N → ℂ) : ℝ :=
  𝔼 x, ‖smooth H q g x‖^2

def profile (A s H q : ℕ) (V : ℕ → ZMod N → ℂ) :=
  𝔼 h : Fin s → ZMod N, meanA A (fun a => energy H q (fun x => full s (V a) x h))

theorem energy_nonneg (H q : ℕ) (g : ZMod N → ℂ) : 0 ≤ energy H q g :=
  expect_nonneg (fun _ _ => sq_nonneg _)

theorem energy_one (H q : ℕ) {g : ZMod N → ℂ} (h : ∀ x, ‖g x‖ ≤ 1) :
    energy H q g ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  have hm : ‖smooth H q g x‖ ≤ 1 := av_one fun _ _ => h _
  simpa using pow_le_pow_left₀ (norm_nonneg _) hm 2

theorem energy_zero (A H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    profile A 0 H q V = meanA A (fun a => energy H q (V a)) := by
  simp only [profile,full,Fintype.expect_const]

theorem energy_shift (H : ℕ) {f w : ZMod N → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, f x * shortAv H w x‖^2 ≤ energy H 1 f := by
  refine (smooth_corr hw).trans (le_of_eq ?_)
  unfold energy
  refine Fintype.expect_equiv (Equiv.addRight (-(H:ZMod N)+1)) _ _ ?_
  intro x
  simp only [smooth,shortAv,Nat.cast_one,one_mul,Equiv.coe_addRight,sub_eq_add_neg,add_assoc]

theorem coeff_shift (g : ZMod N → ℂ) (k t : ZMod N) :
    coeff (fun x => g (x+t)) k = coeff g k * star (character k t) := by
  rw [coeff,coeff,expect_mul]
  refine Fintype.expect_equiv (Equiv.addRight t) _ _ (fun x => ?_)
  rw [Equiv.coe_addRight,character_add,mul_assoc,mul_assoc,← square,character_norm]
  simp

theorem coeff_smooth (H q : ℕ) (g : ZMod N → ℂ) (k : ZMod N) :
    coeff (smooth H q g) k =
      coeff g k * star (𝔼 t ∈ range H, OGPLongProof.Arc.addPhase (q*fraction k*t)) := by
  rw [coeff,star_av,mul_expect]
  simp only [smooth,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl (fun t _ => ?_)
  have h := coeff_shift g k ((q:ZMod N)*t)
  have he : character k ((q:ZMod N)*t) = character ((q:ZMod N)*k) t := by
    unfold character
    ring_nf
  rw [he,dilate_rep] at h
  exact h

theorem energy_atom {e : ℝ} {q H : ℕ} (hh : 0 < H) (he : 0 ≤ e)
    (hs : 32*e*H ≤ 1) {g : ZMod N → ℂ} {k : ZMod N} (hn : near (q*fraction k) e) :
    (‖coeff g k‖/2)^2 ≤ energy H q g := by
  let P := fun t : ℕ => OGPLongProof.Arc.addPhase (q*fraction k*t)
  have h₀ : ‖(𝔼 t ∈ range H, P t) - 1‖ ≤ 1/2 := by
    conv_lhs => rhs; rw [← expect_const (nonempty_range_iff.mpr hh.ne') (1:ℂ)]
    rw [← expect_sub_distrib]
    refine av_le (nonempty_range_iff.mpr hh.ne') ?_
    intro t ht
    refine (near_multiple hn t).trans ?_
    have h' : (t:ℝ) ≤ H := by exact_mod_cast (mem_range.mp ht).le
    linarith [mul_le_mul_of_nonneg_left h' he]
  have h₁ : 1/2 ≤ ‖𝔼 t ∈ range H, P t‖ := by
    have := norm_le_norm_add_norm_sub (𝔼 t ∈ range H, P t) (1:ℂ)
    rw [norm_one] at this
    linarith
  have h₂ : ‖coeff g k‖/2 ≤ ‖coeff (smooth H q g) k‖ := by
    rw [coeff_smooth,norm_mul,norm_star]
    convert mul_le_mul_of_nonneg_left h₁ (norm_nonneg (coeff g k)) using 1
    ring
  refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
  have h₃ := cs univ (fun x => smooth H q g x * character k x)
  simpa only [coeff,energy,norm_mul,character_norm,mul_one] using h₃

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def jump (N q i j : ℕ) : ZMod N := (q:ZMod N) * (j-i : ZMod N)

omit [NeZero N] in
theorem jump_inj {q H : ℕ} (hq : 0 < q) (hN : q*H ≤ N) (i : ℕ) :
    Set.InjOn (jump N q i) (range H) := by
  intro a ha b hb he
  have h₁ := (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hq).trans_le hN
  have h₂ := (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hq).trans_le hN
  unfold jump at he
  rw [mul_sub,mul_sub,sub_left_inj,← Nat.cast_mul,← Nat.cast_mul] at he
  have h₃ := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at h₃
  exact Nat.eq_of_mul_eq_mul_left hq h₃

theorem jump_extend {q H : ℕ} (hq : 0 < q) (hN : q*H ≤ N) (i : ℕ)
    (f : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 j ∈ range H, f (jump N q i j)) ≤ ((N:ℝ)/H) * 𝔼 y, f y := by
  have h : ∑ j ∈ range H, f (jump N q i j) ≤ ∑ y, f y := by
    rw [← sum_image (jump_inj hq hN i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_univ,ZMod.card]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  rw [div_mul_div_comm,mul_comm (N:ℝ) _,mul_div_mul_right _ _ hn.ne']

omit [NeZero N] in
theorem delta_comm (g : ZMod N → ℂ) (a b : ZMod N) :
    delta a (delta b g) = delta b (delta a g) := by
  funext x
  simp only [delta,star_mul',star_star]
  rw [add_right_comm x a b]
  ring

theorem expand_energy (H q : ℕ) (f : ZMod N → ℂ) :
    (energy H q f:ℂ) =
      𝔼 i ∈ range H, 𝔼 j ∈ range H, 𝔼 x, delta (jump N q i j) f x := by
  rw [energy,Complex.ofReal_expect]
  simp_rw [smooth,expand_sq]
  rw [expect_comm]
  refine expect_congr rfl (fun i _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl (fun j _ => ?_)
  refine Fintype.expect_equiv (Equiv.addRight ((q:ZMod N)*i)) _ _ ?_
  intro x
  rw [Equiv.coe_addRight,delta,jump,mul_sub,show x+q*i+(q*j-q*i) = x+q*j by abel]

theorem expansion (s H q : ℕ) (f : ZMod N → ℂ) :
    ((𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) : ℝ) : ℂ) =
      𝔼 i ∈ range H, 𝔼 j ∈ range H, cube s (delta (jump N q i j) f) := by
  rw [Complex.ofReal_expect]
  simp_rw [expand_energy]
  rw [expect_comm]
  refine expect_congr rfl (fun _ _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl (fun j _ => ?_)
  rw [expect_comm]
  simp only [cube,full_delta,delta]

theorem profile_top {s q H : ℕ} (hs : 1 ≤ s) (hh : 0 < H) (hq : 0 < q)
    (hN : q*H ≤ N) (A : ℕ) (f : ZMod N → ℂ) :
    profile A s H q (fun _ => f) ≤ ((N:ℝ)/H)*‖cube (s+1) f‖ := by
  have hle : profile A s H q (fun _ => f) ≤
      𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) :=
    expect_le_expect fun _ _ => meanA_le (energy_nonneg _ _ _) (fun _ _ => le_rfl)
  refine hle.trans ?_
  have hh₀ : 0 ≤ 𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hh₀,expansion,cube_norm_delta hs]
  refine (tri _ _).trans (expect_le (nonempty_range_iff.mpr hh.ne') (fun i _ => ?_))
  exact (tri _ _).trans (jump_extend hq hN i (fun y => ‖cube s (delta y f)‖)
    (fun y => norm_nonneg _))

def row (B a : ℕ) (g : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 r ∈ range (2*B), star (g (x + a • stepB N B r))

omit [NeZero N] in
theorem row_bound (B a : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (x : ZMod N) :
    ‖row B a g x‖ ≤ 1 := av_one fun _ _ => by rw [norm_star]; exact hg _

omit [NeZero N] in
theorem row_mild {B : ℕ} (hB : 0 < B) (a : ℕ) {g : ZMod N → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) : mild a (1/(B:ℝ)) (row B a g) := by
  intro x
  let F := fun r => star (g (x+a • stepB N B r))
  have hF (r : ℕ) : star (g (x+a + a • stepB N B r)) = F (r+1) := by
    unfold F stepB
    rw [Nat.cast_succ,nsmul_eq_mul,nsmul_eq_mul]
    congr 2
    ring
  simp_rw [row,hF]
  have ht : ∑ r ∈ range (2*B), F (r+1) - ∑ r ∈ range (2*B), F r = F (2*B) - F 0 := by
    have h₁ := sum_range_succ F (2*B)
    have h₂ := sum_range_succ' F (2*B)
    linear_combination (norm := abel) h₁ - h₂
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sub_div,ht,norm_div,Complex.norm_natCast,
    card_range,Nat.cast_mul,Nat.cast_ofNat]
  have hf (t) : ‖F t‖ ≤ 1 := by unfold F; rw [norm_star]; exact hg _
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _)))
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem energy_expand_avg (B H q a : ℕ) (g : ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), energy H q (delta (a • stepB N B r) g)) ≤
    𝔼 i ∈ range H, 𝔼 j ∈ range H,
      ‖𝔼 x, delta (jump N q i j) g x * row B a (delta (jump N q i j) g) x‖ := by
  have hp : 0 ≤ 𝔼 r ∈ range (2*B), energy H q (delta (a • stepB N B r) g) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hp,Complex.ofReal_expect]
  simp_rw [expand_energy]
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun i _ => ?_)
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun j _ => le_of_eq ?_)
  rw [expect_comm]
  simp_rw [delta_comm g (jump N q i j)]
  simp only [delta,row,mul_expect]

def rowSize (A B : ℕ) (V : ℕ → ZMod N → ℂ) :=
  meanA A (fun a => ‖𝔼 x, V a x * row B a (V a) x‖)

theorem rowSize_bound {A B H l : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ}
    (hV : Lines (ZMod N) l V) (hB : 0 < B) (hh : 0 < H)
    (hd : 16 ≤ D) (hA : D^(4^l) ≤ A)
    (hc : crtLoss l A H (1/(B:ℝ)) < 1 / D^(4^l)) :
    (rowSize A B V)^2 ≤ 8/D^2 + 2 * meanA A (fun a => energy H 1 (V a)) := by
  let w := fun a : ℕ => if mark A a then row B a (V a) else fun _ => (0:ℂ)
  have hD : 0 < D := by linarith
  have hs : boxSupport A w := by
    constructor
    · intro a x
      unfold w
      split
      · exact row_bound _ _ (hV.bound a) _
      · simp
    · intro a ha x
      have hn : ¬mark A a := fun h => by have := h.2; omega
      simp [w,hn]
  have hm (a : ℕ) : mild a (1/(B:ℝ)) (w a) := by
    unfold w
    split
    · exact row_mild hB a (hV.bound a)
    · intro x; simp
  have hp (a : ℕ) (hn : ¬a.Prime) (x : ZMod N) : w a x = 0 := by simp [w,mark,hn]
  have hu := split_high hV (by positivity) hh hs hm hp hd hA hc
  let T := meanA A fun a => ‖𝔼 x, V a x * shortAv H (w a) x‖
  have ht : T^2 ≤ meanA A (fun a => energy H 1 (V a)) :=
    (meanA_sq _ _).trans (meanA_mono fun a _ => energy_shift H (hs.1 a))
  let P := fun a => ‖𝔼 x, V a x * highPart H (w a) x‖
  have hhigh : meanA A P ≤ 1/D := by
    refine le_trans ?_ hu.le
    unfold meanA size
    refine expect_le_expect (fun i _ => ?_)
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hsum : rowSize A B V ≤ 2 * meanA A P + T := by
    unfold rowSize T
    rw [← meanA_mul,← meanA_add]
    refine meanA_mono (fun a ha => ?_)
    have he (x : ZMod N) : V a x * row B a (V a) x =
        2 * (V a x * highPart H (w a) x) + V a x * shortAv H (w a) x := by
      have hw : w a = row B a (V a) := ite_eq_left ha
      rw [← hw,highPart]
      ring
    simp_rw [he]
    rw [expect_add_distrib,← mul_expect]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hl : 0 ≤ rowSize A B V := meanA_nonneg (fun _ => norm_nonneg _)
  have hi : rowSize A B V ≤ 2/D + T := by
    rw [show (2:ℝ)/D = 2*(1/D) by ring]
    linarith
  apply (pow_le_pow_left₀ hl hi 2).trans
  rw [show (8:ℝ)/D^2 = 2*(2/D)^2 by ring]
  nlinarith [sq_nonneg (2/D-T)]

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def advanced (V : ℕ → ZMod N → ℂ) (B r : ℕ) :=
  fun a => delta (a • stepB N B r) (V a)

def insert (V : ℕ → ZMod N → ℂ) {m : ℕ} (y : Fin m → ZMod N) (z : ZMod N) :=
  fun a => delta z (fun x => full m (V a) x y)

theorem profile_nonneg (A m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    0 ≤ profile A m H q V :=
  expect_nonneg (fun _ _ => meanA_nonneg (fun _ => energy_nonneg _ _ _))

theorem profile_le_one (A m H q : ℕ) {V : ℕ → ZMod N → ℂ} (hv : ∀ a x, ‖V a x‖ ≤ 1) :
    profile A m H q V ≤ 1 :=
  expect_le univ_nonempty fun _ _ => meanA_le zero_le_one fun a _ =>
    energy_one _ _ (fun _ => full_one (hv a) _ _ _)

theorem profile_succ (A m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    profile A (m+1) H q V =
      𝔼 y : Fin m → ZMod N, 𝔼 z, meanA A (fun a => energy H q (insert V y z a)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => ZMod N)
  let F := fun h : Fin (m+1) → ZMod N =>
    meanA A (fun a => energy H q (fun x => full (m+1) (V a) x h))
  have he : profile A (m+1) H q V = 𝔼 p, F (e p) :=
    (Fintype.expect_equiv e _ F (fun _ => rfl)).symm
  rw [he,← univ_product_univ,expect_product,expect_comm]
  simp only [F,e,Fin.consEquiv_apply,full,Fin.tail_cons,Fin.cons_zero,insert]
  rfl

theorem averaged_rows (A B m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r)) ≤
    𝔼 y : Fin m → ZMod N, 𝔼 i ∈ range H, 𝔼 j ∈ range H,
      rowSize A B (insert V y (jump N q i j)) := by
  unfold profile
  rw [expect_comm]
  refine expect_le_expect (fun y _ => ?_)
  rw [← meanA_comm]
  unfold rowSize
  simp_rw [← meanA_comm]
  refine meanA_mono (fun a _ => ?_)
  have hv (r : ℕ) : (fun x => full m (advanced V B r a) x y) =
      delta (a • stepB N B r) (fun x => full m (V a) x y) := by
    funext x
    exact full_delta m _ _ _ _
  simp_rw [hv]
  exact energy_expand_avg B H q a _

theorem averaged_square {A B m H q : ℕ} (V : ℕ → ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r))^2 ≤
    𝔼 y : Fin m → ZMod N, 𝔼 i ∈ range H, 𝔼 j ∈ range H,
      (rowSize A B (insert V y (jump N q i j)))^2 := by
  have h0 : 0 ≤ 𝔼 r ∈ range (2*B), profile A m H q (advanced V B r) :=
    expect_nonneg (fun _ _ => profile_nonneg ..)
  apply (pow_le_pow_left₀ h0 (averaged_rows _ _ _ _ _ V) 2).trans
  refine (sq_av _ _).trans (expect_le_expect fun y _ => ?_)
  refine (sq_av _ _).trans (expect_le_expect fun i _ => ?_)
  exact sq_av _ _

theorem profile_step {A B m l H q H' : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ}
    (hV : Lines (ZMod N) l V) (hB : 0 < B) (hh : 0 < H) (hq : 0 < q) (hN : q*H ≤ N)
    (hh' : 0 < H') (hd : 16 ≤ D) (hA : D^(4^(2*(2^m*l))) ≤ A)
    (hc : crtLoss (2*(2^m*l)) A H' (1/(B:ℝ)) < 1 / D^(4^(2*(2^m*l)))) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r))^2 ≤
      8/D^2 + 2 * (((N:ℝ)/H) * profile A (m+1) H' 1 V) := by
  let F := fun (y : Fin m → ZMod N) z => meanA A (fun a => energy H' 1 (insert V y z a))
  have hF (y : Fin m → ZMod N) (z : ZMod N) : 0 ≤ F y z :=
    meanA_nonneg (fun _ => energy_nonneg _ _ _)
  have he : profile A (m+1) H' 1 V = 𝔼 y, 𝔼 z, F y z := profile_succ ..
  refine (averaged_square V).trans ?_
  rw [he,mul_expect,mul_expect]
  rw [← expect_const (univ_nonempty (α:=Fin m → ZMod N)) (8/D^2),← expect_add_distrib]
  refine expect_le_expect (fun y _ => expect_le (nonempty_range_iff.mpr hh.ne') ?_)
  intro i _
  calc
    _ ≤ 𝔼 j ∈ range H, (8/D^2 + 2 * F y (jump N q i j)) := by
      refine expect_le_expect (fun j _ => ?_)
      exact rowSize_bound ((hV.derive m y).delta _) hB hh' hd hA hc
    _ ≤ _ := by
      rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr hh.ne'),← mul_expect]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jump_extend hq hN i (F y) (hF y))
        (by norm_num))

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

def Law (m l : ℕ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧
    ∀ {D : ℝ} {A B N : ℕ} [NeZero N], 16 ≤ D → 0 < B → (N:ℝ) ≤ 16*(A*B:ℝ) →
      D^K ≤ A → (A:ℝ)^K ≤ N →
      ∃ H : ℕ, 0 < H ∧ (N:ℝ) ≤ D^K * H ∧
        ∀ (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ), Lines (ZMod N) l V →
          (∀ b, ‖β b‖ ≤ 1) → 1/D ≤ bi A B (m+2) V β →
          ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ D^K ∧
            1/D^K ≤ profile A m H q V

theorem density_energy {A N H q : ℕ} [NeZero N] {V : ℕ → ZMod N → ℂ}
    {P : ℕ → Prop} {k : ℕ → ZMod N} {T U R e : ℝ}
    (hp : many A U P) (ha : ∀ a, P a → mark A a)
    (hk : ∀ a, P a → 1/T ≤ ‖coeff (V a) (k a)‖)
    (hn : ∀ a, P a → near (q*fraction (k a)) e)
    (ht : 0 < T) (hu : 0 < U) (hT : T ≤ R) (hU : U ≤ R) (hr : 16 ≤ R)
    (hh : 0 < H) (he : 0 ≤ e) (hs : 32*e*H ≤ 1) :
    1/R^4 ≤ profile A 0 H q V := by
  have hR : 0 < R := by linarith
  have h₁ : 1/R^4 ≤ (1/T/2)^2 * (1/U) := by
    have ht₁ := one_div_le_one_div_of_le ht hT
    have hu₁ := one_div_le_one_div_of_le hu hU
    refine le_trans (b:=(1/R/2)^2 * (1/R)) ?_ (by gcongr)
    field_simp
    linarith
  rw [energy_zero]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_)
  rw [mul_expect]
  refine expect_le_expect ?_
  intro a _
  by_cases h : P a
  · rw [ite_eq_left h,ite_eq_left (ha a h),mul_one]
    refine le_trans ?_ (energy_atom (g:=V a) hh he hs (hn a h))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hk _ h) (by norm_num)) _
  · rw [ite_eq_right h,mul_zero]
    split
    · exact energy_nonneg ..
    · exact le_rfl

theorem law_zero (l : ℕ) : Law 0 l := by
  let K := (l+1)*3*4^l*rankCost l*9 + (2*(2*(2^l)+4)*6+5)
  have hK : 1 ≤ K := by unfold K; omega
  refine ⟨K,hK,?_⟩
  intro D A B N _ hd hb hab ha hN
  let F := D^(l+1)
  let T := 4*F^2
  let U := T^(4^l)
  let R := U^rankCost l
  have hp : 1 ≤ D := by linarith
  have hD : 0 < D := by linarith
  have hF : D ≤ F := le_self_pow₀ hp (by positivity)
  have hf : 16 ≤ F := hd.trans hF
  have hf₀ : 0 < F := by linarith
  have ht : F ≤ T := by unfold T; nlinarith
  have ht' : 16 ≤ T := hf.trans ht
  have hu : T ≤ U := le_self_pow₀ (by linarith) (by positivity)
  have hUR : U ≤ R := (rank_facts (l:=l) (ht'.trans hu)).2.2.2
  have hTR := hu.trans hUR
  have hr := ht'.trans hTR
  have hR : 0 < R := by linarith
  have hR₉ : R^9 ≤ D^K := by
    have h₁ : T ≤ F^3 := by
      unfold T
      linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg F)]
    calc
      _ ≤ ((F^3)^(4^l))^(rankCost l*9) := by
        unfold R U
        rw [pow_mul]
        gcongr
      _ = D^((l+1)*3*4^l*rankCost l*9) := by
        unfold F
        simp only [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hp (Nat.le_add_right ..)
  have hR₈ := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 8 ≤ 9)).trans hR₉
  have hR₁ := (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num : (8:ℕ) ≠ 0)).trans hR₈
  have hra := hR₁.trans ha
  have ha₁ : (16:ℝ) ≤ A := hr.trans hra
  have ha₀ : 0 < A := by exact_mod_cast (show (0:ℝ) < A by linarith)
  have han : (A:ℝ) ≤ N :=
    (le_self_pow₀ (by linarith) (by omega : K ≠ 0)).trans hN
  obtain ⟨H,hh,hh₁,hh₂⟩ := choose_length (by linarith : 2 ≤ R) ((hR₈.trans ha).trans han)
  refine ⟨H,hh,hh₂.trans (mul_le_mul_of_nonneg_right hR₉ (by positivity)),?_⟩
  intro V β hv hβ h
  have hf' := (one_div_le_one_div_of_le hD hF).trans h
  obtain ⟨k,ψ,P,j,hmark,hbig,hnear,hcorr⟩ := select_test ha₀ hb hv.bound hf₀ hβ hf'
  have hm : (2:ℝ)^l ≤ T := by
    apply le_trans _ ht
    unfold F
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ D) _).trans
      (pow_le_pow_right₀ hp (Nat.le_succ _))
  have hl : (l:ℝ) ≤ T := (show (l:ℝ) ≤ 2^l by exact_mod_cast (Nat.lt_two_pow_self (n:=l)).le).trans hm
  have he : 0 ≤ T/(A*B:ℝ) := by positivity
  have he' := small_enough (l:=l) ha₁ hb hab hN (Nat.le_add_left ..) (hTR.trans hra)
  obtain ⟨q,hq,hqr,hgood⟩ := squeeze_character k j hv hmark ht' hl hm hra he he' hnear hcorr
  have hqH : q*H ≤ N := by
    have hq₈ : (q:ℝ) ≤ R^8 :=
      hqr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num))
    exact_mod_cast (mul_le_mul_of_nonneg_right hq₈ (Nat.cast_nonneg (α:=ℝ) H)).trans hh₁
  refine ⟨q,hq,hqH,hqr.trans hR₁,?_⟩
  have hs := atom_length ha₀ hb hab hr hTR hh₁
  have h₄ := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 4 ≤ 9)).trans hR₉
  refine (one_div_le_one_div_of_le (by positivity) h₄).trans ?_
  exact density_energy (k:=k) hgood (fun a hg => hmark a hg.1) (fun a hg => hbig a hg.1)
    (fun _ hg => hg.2) (by positivity) (by positivity) hTR hUR hr hh (by positivity) hs

end OGPLongProof.High

end

noncomputable section
namespace OGPLongProof.High
open Finset
open scoped BigOperators Classical

theorem pick_q {D R : ℝ} {B H N : ℕ} (hD : 16 ≤ D) (hr : D^3 ≤ R) (hb : 0 < B)
    (F : ℕ → ℕ → ℝ) (hF : ∀ r q, 0 ≤ F r q)
    (Z : ℕ → ℝ) (hz : ∀ r, Z r ≤ 1) (h : (1/D)^2 ≤ 2 * 𝔼 r ∈ range (2*B), Z r)
    (hgood : ∀ r, 1/D^3 ≤ Z r →
      ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ R ∧ 1/R ≤ F r q) :
    ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧
      1/R^3 ≤ 𝔼 r ∈ range (2*B), F r q := by
  have hd : 0 < D := by linarith
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hr
  let I := range (2*B)
  let S := (Icc 1 ⌊R⌋₊).filter (fun q => q*H ≤ N)
  have hcard : (S.card : ℝ) ≤ R := by
    apply le_trans _ (Nat.floor_le hp.le)
    exact_mod_cast (show S.card ≤ ⌊R⌋₊ by
      unfold S
      apply le_trans (card_filter_le _ _)
      rw [Nat.card_Icc]
      omega)
  have he (r : ℕ) : Z r ≤ 1/D^3 + R * ∑ q ∈ S, F r q := by
    by_cases h₀ : 1/D^3 ≤ Z r
    · obtain ⟨q,hq,hqN,hqR,hqF⟩ := hgood r h₀
      have hqs : q ∈ S := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hqR⟩,hqN⟩
      have hf := hqF.trans (single_le_sum (f:=F r) (fun q _ => hF _ q) hqs)
      rw [div_le_iff₀ hp,mul_comm] at hf
      exact (hz r).trans (hf.trans (le_add_of_nonneg_left (by positivity)))
    · exact (le_of_not_ge h₀).trans (le_add_of_nonneg_right
        (mul_nonneg hp.le (sum_nonneg fun q _ => hF _ q)))
  by_contra! hn
  have hsum : (𝔼 r ∈ I, ∑ q ∈ S, F r q) ≤ R * (1/R^3) := by
    have hq (q : ℕ) (hq : q ∈ S) : (𝔼 r ∈ I, F r q) ≤ 1/R^3 :=
      (hn q (mem_Icc.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2).le
    have hs := sum_le_sum hq
    simp only [expect_eq_sum_div_card,← sum_div,sum_const,nsmul_eq_mul] at hs
    rw [expect_eq_sum_div_card,sum_comm]
    rw [mul_div_assoc] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/R^3))
  have hh : (𝔼 r ∈ I, Z r) ≤ 1/D^3 + 1/R := by
    apply le_trans (expect_le_expect (s:=I) (fun r _ => he r))
    rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega : 2*B ≠ 0)),
      ← mul_expect]
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_left hsum hp.le).trans (le_of_eq (by field_simp))
  have hx := one_div_le_one_div_of_le (by positivity) hr
  have hl : (1/D)^2 ≤ 4/D^3 := by
    have hu : (1/D)^2 ≤ 2*(1/D^3 + 1/R) :=
      h.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [show (4:ℝ)/D^3 = 4*(1/D^3) by ring]
    linarith
  field_simp at hl
  linarith

theorem profile_gain {R X P Z : ℝ} (hr : 16 ≤ R) (hp : 0 ≤ P)
    (hZ : 1/R^3 ≤ Z) (hX : X ≤ R)
    (h : Z^2 ≤ 8/(R^4)^2 + 2 * (X * P)) : 1/R^8 ≤ P := by
  have hR : 0 < R := by linarith
  have ht := (pow_le_pow_left₀ (by positivity) hZ 2).trans h
  by_contra! hn
  have h₁ := (mul_le_mul_of_nonneg_right hX hp).trans
    (mul_le_mul_of_nonneg_left hn.le hR.le)
  have h₂ : (1/R^3)^2 ≤ 8/(R^4)^2 + 2*(R * (1/R^8)) := by linarith
  field_simp at h₂
  nlinarith

theorem bi_one {A B s N : ℕ} [NeZero N] {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ}
    (hv : ∀ a x, ‖V a x‖ ≤ 1) (hb : ∀ b, ‖β b‖ ≤ 1) : bi A B s V β ≤ 1 := by
  exact meanA_le zero_le_one (fun a _ =>
    av_one fun b _ => bound_mul (hb b) (dual_one (hv a) _ _))

theorem lift_profile {A B m l N H : ℕ} [NeZero N] {D R : ℝ}
    (hD : 16 ≤ D) (hr : D^3 ≤ R) (hb : 0 < B)
    (ih : ∀ (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ), Lines (ZMod N) (2*l) V →
      (∀ b, ‖β b‖ ≤ 1) → 1/D^3 ≤ bi A B (m+2) V β →
      ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ R ∧ 1/R ≤ profile A m H q V)
    {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ} (hv : Lines (ZMod N) l V) (hβ : ∀ b, ‖β b‖ ≤ 1)
    (h : 1/D ≤ bi A B (m+1+2) V β) :
    ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ 1/R^3 ≤
      𝔼 r ∈ range (2*B), profile A m H q (advanced V B r) := by
  have hpos : 0 < D := by linarith
  let Y := fun r => advanced V B r
  let Z := fun r => bi A B (m+2) (Y r) (nextB B β r)
  have hline (r) : Lines (ZMod N) (2*l) (Y r) := hv.dilated (stepB N B r)
  have hstep : (1/D)^2 ≤ 2 * 𝔼 r ∈ range (2*B), Z r :=
    (pow_le_pow_left₀ (by positivity) h 2).trans (bi_step A B (m+2) hv.bound β)
  exact pick_q hD hr hb (fun r q => profile A m H q (Y r))
    (fun _ _ => profile_nonneg ..) Z
    (fun r => bi_one (hline r).bound (nextB_one hβ B r))
    hstep (fun r => ih _ _ (hline r) (nextB_one hβ B r))

theorem law_succ {m l : ℕ} (hi : Law m (2*l)) : Law (m+1) l := by
  obtain ⟨k,hk,ih⟩ := hi
  let L := 2*(2^m*l)
  let J := 3*k*4*4^L*5 + 2*(2^L) + 8 + 3*k*8
  have hk' : 1 ≤ J := by unfold J; omega
  refine ⟨J,hk',?_⟩
  intro D A B N _ hd hb hab ha hN
  let R := (D^3)^k
  let E := (R^4)^(4^L)
  have hp : 1 ≤ D := by linarith
  have hD : 16 ≤ D^3 := hd.trans (le_self_pow₀ hp (by norm_num))
  have h₁ : D^3 ≤ R := le_self_pow₀ (by linarith) (by omega)
  have hr := hD.trans h₁
  have hr' : 16 ≤ R^4 := hr.trans (le_self_pow₀ (by linarith) (by norm_num))
  have he := hr'.trans (le_self_pow₀ (by linarith : 1 ≤ R^4) (by positivity : 4^L ≠ (0:ℕ)))
  have he₅ : E^5 ≤ D^J := by
    rw [show E^5 = D^(3*k*4*4^L*5) by unfold E R; simp only [pow_mul]]
    exact pow_le_pow_right₀ hp (by unfold J; omega)
  have hr₈ : R^8 ≤ D^J := by
    rw [show R^8 = D^(3*k*8) by unfold R; simp only [pow_mul]]
    exact pow_le_pow_right₀ hp (by unfold J; omega)
  have hE : E ≤ D^J := (le_self_pow₀ (by linarith : 1 ≤ E) (by norm_num)).trans he₅
  have hR : R ≤ D^J := (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num)).trans hr₈
  have hea := hE.trans ha
  have ha₁ : (16:ℝ) ≤ A := he.trans hea
  have ha' : (A:ℝ) ≤ N := (le_self_pow₀ (by linarith) (by omega : J ≠ 0)).trans hN
  have hk₁ : (A:ℝ)^k ≤ N :=
    (pow_le_pow_right₀ (by linarith) (by unfold J; omega : k ≤ J)).trans hN
  obtain ⟨H,hH,hHR,hh⟩ := ih hD hb hab (hR.trans ha) hk₁
  have he₄ : E^4 ≤ D^J := (pow_le_pow_right₀ (by linarith : 1 ≤ E) (by decide : 4 ≤ 5)).trans he₅
  obtain ⟨H',hH',h₄,h₅⟩ := choose_length (by linarith : 2 ≤ E) ((he₄.trans ha).trans ha')
  refine ⟨H',hH',h₅.trans (mul_le_mul_of_nonneg_right he₅ (by positivity)),?_⟩
  intro V β hv hβ h
  obtain ⟨q,hq,hqN,hprof⟩ := lift_profile hd h₁ hb hh hv hβ h
  have hL : (2:ℝ)^L ≤ E := by
    have hsmall : L ≤ 4^L := (Nat.lt_two_pow_self (n:=L)).le.trans
      (Nat.pow_le_pow_left (by norm_num) _)
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ R^4) L).trans
      (pow_le_pow_right₀ (by linarith) hsmall)
  have hc := crt_enough hea he hL hb hab hN (by unfold J; omega) h₄
  have ht := profile_step hv hb hH hq hqN hH' hr' hea hc
  have hX : (N:ℝ)/H ≤ R := (div_le_iff₀ (by positivity)).mpr hHR
  have hH'N : H' ≤ N := by
    have hle : (1:ℝ) ≤ E^4 := one_le_pow₀ (by linarith)
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) H') hle).trans h₄
  refine ⟨1,by norm_num,by simpa,by simp; exact one_le_pow₀ hp,?_⟩
  have hr₀ : 0 < R := by linarith
  exact (one_div_le_one_div_of_le (by positivity) hr₈).trans
    (profile_gain hr (profile_nonneg ..) hprof hX ht)

theorem all_laws (m l : ℕ) : Law m l := by
  induction m generalizing l with
  | zero => exact law_zero l
  | succ m ih => exact law_succ (ih (2*l))

theorem bilinear_lower (s : ℕ) (hs : 2 ≤ s) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {D : ℝ} {A B N : ℕ} [NeZero N],
      16 ≤ D → 0 < B → (N:ℝ) ≤ 16*(A*B:ℝ) →
      D^K ≤ A → (A:ℝ)^K ≤ N → ∀ (g : ZMod N → ℂ) (β : ℕ → ℂ),
      (∀ x, ‖g x‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      1/D ≤ bi A B (s+1) (fun _ => g) β →
      1/D^(2*K) ≤ ‖cube s g‖ := by
  obtain ⟨m,rfl⟩ : ∃ m, s = m+1 := ⟨s-1,by omega⟩
  obtain ⟨K,hK,h⟩ := all_laws m 1
  refine ⟨K,hK,?_⟩
  intro D A B N _ hd hb hab ha hn g β hg hβ hbi
  have hp : 0 < D := by linarith
  obtain ⟨H,hH,hH₁,hw⟩ := h hd hb hab ha hn
  obtain ⟨q,hq,hqN,_,hc⟩ := hw _ β (Lines.constant hg) hβ hbi
  have h₁ := hc.trans (profile_top (by omega : 1 ≤ m) hH hq hqN A g)
  have hh : (N:ℝ)/H ≤ D^K := (div_le_iff₀ (by positivity)).mpr hH₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [two_mul,pow_add,← div_div,div_le_iff₀ (by positivity),mul_comm _ (D^K)]
  exact h₂

end OGPLongProof.High

end
