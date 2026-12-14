import Conjectures.Goldbach.Ogp02GowersShort.Lines

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

open Polynomial

def near (x e : ℝ) := ∃ z : ℤ, |x-z| ≤ e

def many (A : ℕ) (D : ℝ) (P : ℕ → Prop) : Prop :=
  1 / D ≤ 𝔼 a ∈ range (2*A), (if P a then (1:ℝ) else 0)

theorem near.mono {x e e' : ℝ} (h : near x e) (he : e ≤ e') : near x e' := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,h.trans he⟩

theorem near.sub {x y e e' : ℝ} (h : near x e) (h' : near y e') :
    near (x-y) (e+e') := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  refine ⟨m-n,?_⟩
  rw [Int.cast_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hm hn)

theorem near.neg {x e : ℝ} (h : near x e) : near (-x) e := by
  obtain ⟨m,hm⟩ := h
  refine ⟨-m,?_⟩
  rwa [Int.cast_neg,neg_sub_neg,abs_sub_comm]

theorem near.scale {x e : ℝ} (h : near x e) (q : ℤ) :
    near (q*x) (|(q:ℝ)| * e) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨q*m,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

theorem near.exact_of_small {x e : ℝ} (h : near x e) (hx : |x| < 1/2) : |x| ≤ e := by
  obtain ⟨m,hm⟩ := h
  by_contra! hn
  have ht : |(m:ℝ)| < 1 := by
    have h₀ : |(m:ℝ)| ≤ |x| + |x-m| := by
      simpa only [sub_sub_cancel] using abs_sub x (x-m)
    linarith
  have : |m| < 1 := by exact_mod_cast ht
  have : m = 0 := by have := abs_lt.mp this; omega
  simp [this] at hm
  linarith

theorem many.weaken {D E : ℝ} {A : ℕ} {P Q : ℕ → Prop} (h : many A D P)
    (hd : 0 < D) (he : D ≤ E) (hp : ∀ a, P a → Q a) : many A E Q := by
  refine (one_div_le_one_div_of_le hd he).trans (h.trans (expect_le_expect ?_))
  intro a _
  by_cases h : P a
  · simp [h,hp a h]
  · simp [h]; split <;> norm_num

theorem many.exists_pt {D : ℝ} {A : ℕ} {P : ℕ → Prop} (h : many A D P)
    (hd : 0 < D) : ∃ a, P a := by
  by_contra! hn
  unfold many at h
  simp only [ite_eq_right (hn _),expect_eq_zero (f:=fun _ : ℕ => (0:ℝ)) (fun _ _ => rfl)] at h
  exact (by positivity : (0:ℝ) < 1/D).not_ge h

theorem many.diff {D : ℝ} {A : ℕ} {P : ℕ → Prop} (h : many A D P)
    (hd : 16 ≤ D) (ha : D^4 ≤ A) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D^4 ∧ many A (D^4) (fun a => P a ∧ P (a+d)) := by
  have hD : 0 < D := by linarith
  obtain ⟨K,R,hk,hK,hr,hs,hstep⟩ := stride hd ha false
  let W : ℕ → ZMod 1 → ℂ := fun a _ => if P a then 1 else 0
  have hw : boxSupport A W := by
    constructor
    · intro a x
      unfold W
      split <;> simp
    · intro a h x
      have : ¬ P a := by intro h₁; have := hp a h₁; omega
      simp [W,this]
  have hv : 1/D ≤ size A (fun a x => (fun _ : ZMod 1 => (1:ℂ)) (x+a • (0:ZMod 1)) * W a x) := by
    simpa only [many,size,W,one_mul,Fintype.expect_const,apply_ite norm,norm_one,norm_zero] using h
  obtain ⟨d,h₁,h₂,h₃⟩ := drop_core hk hK hs (fun _ : ZMod 1 => 1) 0 W
    (fun _ => by simp) hw (by positivity) hv
  refine ⟨d,hr.trans_le h₁,by simpa using hstep d h₁ h₂,?_⟩
  have h₄ : 1/D^4 ≤ (1/D)^2/2 := by
    rw [div_pow,one_pow,div_div,one_div_le_one_div (by positivity) (by positivity)]
    have hh : 2 ≤ D^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
  refine (h₄.trans h₃).trans (expect_le_expect ?_)
  intro a _
  by_cases h₁ : P a <;> by_cases h₂ : P (a+d) <;> simp [High.diff,W,h₁,h₂]

theorem poly_step {p : ℤ[X]} (hn : 0 < p.natDegree) {d : ℕ} (hd : 0 < d) :
    p - taylor (d:ℤ) p ≠ 0 ∧ (p - taylor (d:ℤ) p).natDegree < p.natDegree := by
  have h₀ : p ≠ 0 := by intro h; simp [h] at hn
  have hnz : p - taylor (d:ℤ) p ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hall (k : ℕ) : p.eval ((k:ℤ)*d) = p.eval 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,add_mul,one_mul,← taylor_eval,← he,ih]
    have hin : Set.Infinite (Set.range (fun k : ℕ => (k:ℤ)*d)) := by
      apply Set.infinite_range_of_injective
      intro i j h
      exact_mod_cast mul_right_cancel₀ (by positivity : (d:ℤ) ≠ 0) h
    have hp : p = C (p.eval 0) := by
      refine eq_of_infinite_eval_eq _ _ (hin.mono ?_)
      rintro _ ⟨k,rfl⟩
      simp [hall]
    have : p.natDegree = 0 := by rw [hp,natDegree_C]
    omega
  have hdeg := degree_sub_lt_left (show p.degree = (taylor (d:ℤ) p).degree by
    rw [degree_taylor]) h₀ (leadingCoeff_taylor _ _).symm
  exact ⟨hnz, (natDegree_lt_natDegree hnz hdeg)⟩

def tame (p : ℤ[X]) (D : ℝ) (k : ℕ) : Prop :=
  ∀ a : ℕ, |((p.eval (a:ℤ) : ℤ):ℝ)| ≤ (D * (1+a))^k

theorem tame_step {D : ℝ} {k : ℕ} {d : ℕ} {p : ℤ[X]} (h : tame p D k)
    (hd : 16 ≤ D) (hk : 1 ≤ k) (hd' : (d:ℝ) ≤ D^4) :
    tame (p - taylor (d:ℤ) p) (D^6) k := by
  have hp : 0 < D := by linarith
  intro a
  rw [eval_sub,taylor_eval,← Nat.cast_add,Int.cast_sub]
  have h₁ : (D * (1+a))^k ≤ (D * (1+↑(a+d : ℕ)))^k := by gcongr; omega
  have h₂ : 1 ≤ D^4 := one_le_pow₀ (by linarith)
  have h₃ : 2*D*(1+d) ≤ D^6 := by
    have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D^5)
    have h₅ := mul_le_mul_of_nonneg_left (by linarith : 1+(d:ℝ) ≤ 2*D^4) hp.le
    linarith [show 0 ≤ D^5 by positivity]
  have h₆ : 2*(D*(1+↑(a+d : ℕ))) ≤ D^6 * (1+a) := by
    rw [Nat.cast_add]
    have h₇ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 1+(a:ℝ))
    linarith [show 0 ≤ D * (d:ℝ) * a by positivity]
  refine (abs_sub _ _).trans ((add_le_add ((h _).trans h₁) (h _)).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ (2:ℝ)^k * (D * (1+↑(a+d : ℕ)))^k :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; gcongr

theorem poly_const {k A : ℕ} {D e ψ : ℝ} {P : ℕ → Prop} {p : ℤ[X]}
    (hD : 0 < D) (hp : p ≠ 0) (hdeg : p.natDegree = 0) (ht : tame p D k)
    (hm : many A D P) (hn : ∀ a : ℕ, P a → near (((p.eval ↑a : ℤ) : ℝ) * ψ) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^k ∧ near (q*ψ) e := by
  obtain ⟨a,h⟩ := hm.exists_pt hD
  have h₀ := eq_C_of_natDegree_eq_zero hdeg
  have h₁ : p.eval (a:ℤ) = p.eval 0 := by rw [h₀,eval_C,eval_C]
  have h₂ : p.eval 0 ≠ 0 := by
    intro h
    have hh := congrArg (eval 0) h₀
    rw [eval_C] at hh
    apply hp
    rw [h₀,← hh,h,map_zero]
  have ha₀ := hn a h
  rw [h₁] at ha₀
  refine ⟨(p.eval 0).natAbs,Int.natAbs_pos.mpr h₂,?_,?_⟩
  · simpa using ht 0
  · have hh : ((p.eval 0).natAbs:ℝ) = |((p.eval 0:ℤ):ℝ)| := by simp
    rw [hh,abs_eq_max_neg]
    rcases le_total ((p.eval 0 : ℤ):ℝ) (-((p.eval 0 : ℤ):ℝ)) with h | h
    · rw [max_eq_right h,neg_mul]
      exact ha₀.neg
    · rw [max_eq_left h]
      exact ha₀

theorem poly_return {m k A : ℕ} {D e ψ : ℝ} {P : ℕ → Prop} {p : ℤ[X]}
    (hd : 16 ≤ D) (ha : D^(6^m) ≤ A) (hk : 1 ≤ k)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ m) (ht : tame p D k)
    (hm : many A D P) (hb : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (he : 0 ≤ e) (hn : ∀ a : ℕ, P a → near (((p.eval ↑a : ℤ) : ℝ) * ψ) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (D^(6^m))^k ∧ near (q*ψ) ((2:ℝ)^m*e) := by
  induction m generalizing D e P p with
  | zero =>
    simpa only [pow_zero,pow_one,one_mul] using
      poly_const (by linarith : 0 < D) hp (Nat.eq_zero_of_le_zero hdeg) ht hm hn
  | succ m ih =>
    have hD : 0 < D := by linarith
    have h₆ : 16 ≤ D^6 := hd.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hx : D^(6^(m+1)) = (D^6)^(6^m) := by rw [← pow_mul,pow_succ']
    have h₄ : D^4 ≤ D^(6^(m+1)) := by
      gcongr
      · linarith
      · rw [pow_succ]; have := Nat.one_le_pow m 6 (by decide); omega
    by_cases hzero : p.natDegree = 0
    · obtain ⟨q,hq,h₁,h₂⟩ := poly_const hD hp hzero ht hm hn
      have hle : D ≤ D^(6^(m+1)) := le_self_pow₀ (by linarith) (by positivity)
      refine ⟨q,hq,h₁.trans (by gcongr),h₂.mono ?_⟩
      exact le_mul_of_one_le_left he (one_le_pow₀ (by norm_num))
    obtain ⟨d,hp',hd',hm'⟩ := hm.diff hd (h₄.trans ha) hb
    obtain ⟨hz,hl⟩ := poly_step (Nat.pos_of_ne_zero hzero) hp'
    rw [hx] at ha ⊢
    have hle : D^4 ≤ D^6 := by gcongr <;> linarith
    let P' := fun a => P a ∧ P (a+d)
    have h₀ : many A (D^6) P' := hm'.weaken (by positivity) hle (fun _ h => h)
    have hn' (a : ℕ) (h : P' a) :
        near ((((p - taylor (d:ℤ) p).eval ↑a : ℤ) : ℝ) * ψ) (e+e) := by
      rw [eval_sub,taylor_eval,← Nat.cast_add,Int.cast_sub,sub_mul]
      exact (hn a h.1).sub (hn (a+d) h.2)
    obtain ⟨q,hq,hq',hq''⟩ :=
      ih h₆ ha hz (by omega) (tame_step ht hd hk hd') h₀ (fun a h => hb a h.1)
        (add_nonneg he he) hn'
    refine ⟨q,hq,hq',?_⟩
    rwa [pow_succ, mul_assoc,two_mul]

end OGPWindow.High
