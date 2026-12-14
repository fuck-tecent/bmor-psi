import Conjectures.Goldbach.Ogp02GowersShort.Numerator

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {G : Type}

theorem prod_steps {T : ℝ} {A : ℕ} {L : List (ℕ × G)} (hs : steps A T true L)
    (ht : 0 < T) : (A:ℝ)^L.length ≤ T^L.length * prodD L := by
  induction L with
  | nil => simp [prodD]
  | cons u L ih =>
    have h : (A:ℝ) ≤ T*u.1 := (hs u (by simp)).2.2
    have h₁ := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    have h₂ := mul_le_mul h h₁ (by positivity) (by positivity)
    rw [List.length_cons,pow_succ',pow_succ' T,show prodD (u::L) = u.1 * prodD L by
      simp [prodD],Nat.cast_mul]
    exact h₂.trans (le_of_eq (by ring))

theorem recip_wide {T W : ℝ} {a A : ℕ} {L : List (ℕ × G)} (hs : steps A T true L)
    (hT : 1 ≤ T) (ha : 0 < a) (hA : 0 < A) (hb : a+spanD L ≤ 2*A)
    (hw : (2*T)^(L.length+1) ≤ W) :
    1 ≤ (A:ℝ) * W * walk L recip a := by
  have ht : 0 < T := by linarith
  have h₁ := prod_steps hs ht
  have h₂ : 1 ≤ (A:ℝ) * (2*T)^(L.length+1) *
      ((prodD L:ℝ) / (2*A:ℝ)^(L.length+1)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_pow,mul_pow 2 T]
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hT (Nat.le_succ _)) (Nat.cast_nonneg _))
    calc
      _ = (A:ℝ) * 2^(L.length+1) * A^L.length := by rw [pow_succ (A:ℝ)]; ring
      _ ≤ (A:ℝ) * 2^(L.length+1) * (T^(L.length+1) * prodD L) :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  refine h₂.trans (mul_le_mul (by gcongr) (le_trans ?_ (recip_lower L a ha))
    (by positivity) (by have : 0 < W := lt_of_lt_of_le (by positivity) hw; positivity))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb) _

theorem near.remove_int {z : ℤ} {x e : ℝ} (h : near x e) : near (x-z) e := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n-z,?_⟩
  rwa [Int.cast_sub,sub_sub_sub_cancel_right]

theorem sharpen {L : List (ℕ × G)} {a A q : ℕ} {p : ℤ} {ψ e W : ℝ}
    (ha : 0 < a) (hw : 0 ≤ W)
    (hl : 1 ≤ (A:ℝ)*W*walk L recip a)
    (hs : |(((numPoly L).eval (a:ℤ) : ℤ):ℝ)| * |q*ψ-p| < 1/2)
    (hn : near ((((numPoly L).eval (a:ℤ) : ℤ):ℝ) * ψ) ((denD L a:ℝ)*(2^L.length*e))) :
    |q*ψ-p| ≤ (A:ℝ)*W*(q*(2^L.length*e)) := by
  let b := (numPoly L).eval (a:ℤ)
  have h₁ := (hn.scale (q:ℤ)).remove_int (z:=b*p)
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Int.cast_mul] at h₁
  change near (q * ((b:ℝ)*ψ) - (b:ℝ)*p) _ at h₁
  rw [show (q:ℝ)*((b:ℝ)*ψ) - (b:ℝ)*p = b*(q*ψ-p) by ring] at h₁
  have h₂ := h₁.exact_of_small (by rw [abs_mul]; exact hs)
  have hc : 0 ≤ walk L recip a := recip_positive G L.length _ le_rfl a ha
  have hb : (b:ℝ) = denD L a * walk L recip a := num_recip L ha
  rw [abs_mul,hb,abs_of_nonneg (by positivity : (0:ℝ) ≤ denD L a * walk L recip a),
    mul_assoc,mul_left_comm (q:ℝ)] at h₂
  have h₃ := le_of_mul_le_mul_left h₂ (by exact_mod_cast denD_pos L ha)
  calc
    _ ≤ (A:ℝ)*W*walk L recip a * |q*ψ-p| :=
      le_mul_of_one_le_left (abs_nonneg _) hl
    _ ≤ _ := by rw [mul_assoc ((A:ℝ)*W)]; exact mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem prime_recover {L : List (ℕ × G)} {a A : ℕ} {f : ℕ → ℝ} {e : ℝ}
    (ha : a.Prime) (ha₁ : A ≤ a) (hs : ∀ u ∈ L, 0 < u.1)
    (hb : Good L (fun b => b < 2*A) a) (j : ℕ → ℤ)
    (hc : Good L (fun b => |f b - (j b:ℝ) / b| ≤ e) a)
    (hz : ∃ z : ℤ, walk L f a = z)
    (he : (denD L a:ℝ) * (2^L.length * e) < 1) : near (f a) e := by
  obtain ⟨z,hz⟩ := hz
  have h := walk_error (f:=f) (g:=fun b => (j b:ℝ) / b) hc
  have hs' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) he
  rw [hz,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (denD L a)),← abs_mul,mul_sub,
    ← num_walk L j ha.pos] at hs'
  have hi : |(denD L a:ℤ)*z - numerator L j a| < 1 := by exact_mod_cast hs'
  have heq : numerator L j a = (denD L a:ℤ)*z := by have := abs_lt.mp hi; omega
  have hdiv : (a:ℤ) ∣ numerator L j a := by
    rw [heq,denD_eq,Nat.cast_mul,mul_assoc]
    exact dvd_mul_right _ _
  have hg : (a:ℤ) ∣ j a * (tailD L a:ℤ) := by
    simpa using dvd_sub hdiv (num_dvd (L:=L) j a)
  obtain ⟨r,hr⟩ := (tail_coprime ha ha₁ hs hb).isCoprime.dvd_of_dvd_mul_right hg
  have hx : (0:ℝ) < a := by exact_mod_cast ha.pos
  have hv : (j a:ℝ)/a = r := by rw [hr,Int.cast_mul,Int.cast_natCast]; field_simp
  refine ⟨r,?_⟩
  rw [← hv]
  exact hc.origin

theorem recenter {A b q : ℕ} {W e ψ M f : ℝ} {j p : ℤ}
    (hA : 0 < A) (hb : A ≤ b) (hw : 2 ≤ W) (he : 0 ≤ e)
    (hm : M ≤ W) (hq : (q:ℝ) ≤ W) (hψ : |q*ψ-p| ≤ (A:ℝ)*W*(q*(M*e)))
    (hf : |f - ((j:ℝ) / b + ψ * recip b)| ≤ e) :
    |q*f - ((((q:ℤ)*j+p:ℤ):ℝ) / b)| ≤ W^4 * e := by
  have hx : (0:ℝ) < b := by exact_mod_cast hA.trans_le hb
  have hp : 0 < W := by linarith
  have h₁ : |(q*ψ-p) / b| ≤ W * (q * (W*e)) := by
    rw [abs_div,abs_of_pos hx,div_le_iff₀ hx]
    refine hψ.trans ?_
    rw [mul_comm _ (b:ℝ),← mul_assoc (b:ℝ) W]
    exact mul_le_mul (by gcongr) (by gcongr) (by
      have hpp : 0 ≤ (q:ℝ)*(M*e) := nonneg_of_mul_nonneg_right
        ((abs_nonneg _).trans hψ) (by positivity)
      exact hpp) (by positivity)
  have h₂ : |q*(f - ((j:ℝ)/b + ψ*recip b))| ≤ (q:ℝ)*e := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [show (q:ℝ)*f - ((q:ℝ)*j+p)/b =
    q*(f - ((j:ℝ)/b + ψ*recip b)) + (q*ψ-p)/b by unfold recip; ring]
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  have hr : 1+W^2 ≤ W^3 := by
    have : 1 ≤ W^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg W)]
  calc
    _ = (q:ℝ) * (1+W^2) * e := by ring
    _ ≤ W * W^3 * e := by gcongr
    _ = _ := by ring

def rankCost (l : ℕ) : ℕ := 4 * 6^(2^l) * 2^l + 2 * (l+1)

def smallScale (l A : ℕ) : ℝ := (2*(A:ℝ))^(2*(2^l)+4)

theorem scale_facts {A l : ℕ} (ha : (2:ℝ) ≤ A) :
    1 ≤ smallScale l A ∧ (A:ℝ) ≤ smallScale l A ∧
    (2*A:ℝ)^(2^l) ≤ smallScale l A ∧
    (2*(1+↑(2*A : ℕ)):ℝ)^(2^l) ≤ smallScale l A ∧
    (2:ℝ)^(2^l) ≤ smallScale l A := by
  have h₁ : (1:ℝ) ≤ 2 * A := by linarith
  have h₂ : (2*A:ℝ)^(2^l) ≤ smallScale l A :=
    pow_le_pow_right₀ h₁ (by omega)
  have h₃ : (2*A:ℝ) ≤ (2*A:ℝ)^(2^l) :=
    le_self_pow₀ h₁ (by positivity)
  refine ⟨h₁.trans (h₃.trans h₂), (by linarith : (A:ℝ) ≤ 2*A).trans (h₃.trans h₂),
    h₂,?_,le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) _) h₂⟩
  refine le_trans (b:=((2*A:ℝ)^2)^(2^l)) (pow_le_pow_left₀ (by positivity) ?_ _) ?_
  · push_cast
    nlinarith
  · rw [← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)

theorem rank_facts {l : ℕ} {D : ℝ} (hd : 16 ≤ D) :
    (D^4)^(6^(2^l)) ≤ D^rankCost l ∧
      ((D^4)^(6^(2^l)))^(2^l) ≤ D^rankCost l ∧
      (2*D)^(l+1) ≤ D^rankCost l ∧ D ≤ D^rankCost l := by
  have hp : 1 ≤ D := by linarith
  have hn : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
  have h : ((D^4)^(6^(2^l)))^(2^l) ≤ D^rankCost l := by
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact pow_le_pow_right₀ hp (Nat.le_add_right ..)
  refine ⟨(le_self_pow₀ (one_le_pow₀ (one_le_pow₀ hp)) (by omega)).trans h,h,?_,
    le_self_pow₀ hp (by unfold rankCost; positivity)⟩
  refine le_trans (b:=(D^2)^(l+1)) (pow_le_pow_left₀ (by nlinarith) (by nlinarith) _) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hp (Nat.le_add_left ..)

end OGPWindow.High
