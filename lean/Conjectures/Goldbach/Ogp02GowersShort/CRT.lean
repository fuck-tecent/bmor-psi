import Conjectures.Goldbach.Ogp02GowersShort.Residue

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]
variable {W : ℕ → ZMod N → ℂ} {κ : ℝ}

def tailChain : List (ℕ × ZMod N) → (ℕ → ZMod N → ℂ) → ℕ → ZMod N → ℂ
  | [], _, _, _ => 1
  | u::L, w, a, x => tailChain L w a x * star (chain L w (a+u.1) (x+u.2))

omit [NeZero N] in
theorem origin_split (L : List (ℕ × ZMod N)) (w : ℕ → ZMod N → ℂ) (a : ℕ) (x : ZMod N) :
    chain L w a x = w a x * tailChain L w a x := by
  induction L with
  | nil => simp [chain,tailChain]
  | cons u L ih => rw [chain,diff,ih,tailChain,mul_assoc]

omit [NeZero N] in
theorem tail_bound {A : ℕ} (h : boxSupport A W) (L : List (ℕ × ZMod N))
    (a : ℕ) (x : ZMod N) : ‖tailChain L W a x‖ ≤ 1 := by
  induction L with
  | nil => simp [tailChain]
  | cons u L ih =>
    exact bound_mul ih (by rw [norm_star]; exact (h.chain L).1 _ _)

omit [NeZero N] in
theorem chain_good {P : ℕ → Prop} {L : List (ℕ × ZMod N)} {a : ℕ}
    {x : ZMod N} (hw : ∀ a, ¬P a → ∀ x, W a x = 0)
    (h : chain L W a x ≠ 0) : Good L P a := by
  induction L generalizing a x with
  | nil =>
    change P a
    by_contra hn
    exact h (hw _ hn _)
  | cons u L ih =>
    rw [chain,diff] at h
    exact ⟨ih (left_ne_zero_of_mul h),ih (fun hz => by rw [hz,star_zero,mul_zero] at h; contradiction)⟩

omit [NeZero N] in
theorem chain_translate {A : ℕ} (h : boxSupport A W) (hκ : 0 ≤ κ) (hm : ∀ a, mild a κ (W a))
    (L : List (ℕ × ZMod N)) (a : ℕ) (x : ZMod N) (t : ℕ) (hd : denD L a ∣ t) :
    ‖chain L W a (x+t) - chain L W a x‖ ≤ 2^L.length * (t*κ) := by
  induction L generalizing a x with
  | nil =>
    simp only [chain,List.length_nil,pow_zero,one_mul]
    exact (hm a).multiple hκ hd x
  | cons u L ih =>
    have h₁ := ih a x (dvd_of_mul_right_dvd hd)
    have h₂ := ih (a+u.1) (x+u.2) (dvd_of_mul_left_dvd hd)
    rw [chain,diff,diff,add_right_comm x, List.length_cons,pow_succ',mul_assoc,two_mul]
    apply (product_error (by rw [norm_star]; exact (h.chain L).1 _ _) ((h.chain L).1 _ _)).trans
    rw [← star_sub,norm_star]
    exact add_le_add h₁ h₂

omit [NeZero N] in
theorem tail_translate {A : ℕ} (h : boxSupport A W) (hκ : 0 ≤ κ) (hm : ∀ a, mild a κ (W a))
    (L : List (ℕ × ZMod N)) (a : ℕ) (x : ZMod N) (t : ℕ) (hd : tailD L a ∣ t) :
    ‖tailChain L W a (x+t) - tailChain L W a x‖ ≤ 2^L.length * (t*κ) := by
  induction L with
  | nil =>
    simp only [tailChain,sub_self,norm_zero]
    positivity
  | cons u L ih =>
    have h₁ := ih (dvd_of_mul_right_dvd hd)
    have h₂ := chain_translate h hκ hm L (a+u.1) (x+u.2) t (dvd_of_mul_left_dvd hd)
    rw [tailChain,tailChain,add_right_comm x, List.length_cons,pow_succ',mul_assoc,two_mul]
    apply (product_error (by rw [norm_star]; exact (h.chain L).1 _ _) (tail_bound h L _ _)).trans
    rw [← star_sub,norm_star]
    exact add_le_add h₁ h₂

theorem crt_raw {A a H : ℕ} {w : ℕ → ZMod N → ℂ}
    (hκ : 0 ≤ κ) (hh : 0 < H) (hb : boxSupport A W)
    (hm : ∀ a, mild a κ (w a)) (hw : ∀ a, W a = highPart H (w a))
    (L : List (ℕ × ZMod N)) (ha : 0 < a) (hg : Nat.Coprime a (tailD L a)) :
    ‖𝔼 x, chain L W a x‖ ≤
      ((tailD L a:ℝ)+H/a)*κ + 2^L.length * (denD L a*κ) := by
  let R := tailD L a
  let f := chain L W a
  have hmi (a) : mild a κ (W a) := by rw [hw]; exact (hm a).high hh
  have h₁ (x : ZMod N) :
      ‖𝔼 j ∈ range a, f (x+↑(j*R:ℕ))‖ ≤
      ((R:ℝ)+H/a)*κ + 2^L.length * (denD L a*κ) := by
    let g := fun j : ℕ => W a (x+↑(j*R:ℕ)) * tailChain L W a x
    have hg₁ : ‖𝔼 j ∈ range a, g j‖ ≤ ((R:ℝ)+H/a)*κ := by
      unfold g
      rw [← expect_mul,norm_mul]
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (tail_bound hb L _ _))
      rw [hw a]
      exact (hm a).high_mean hκ ha hg hh x
    have hg₂ : ‖(𝔼 j ∈ range a, f (x+↑(j*R:ℕ))) -
        (𝔼 j ∈ range a, g j)‖ ≤ 2^L.length * (denD L a*κ) := by
      rw [← expect_sub_distrib]
      refine av_le (nonempty_range_iff.mpr ha.ne') ?_
      intro j hj
      unfold f g
      rw [origin_split,← mul_sub,norm_mul]
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (hb.1 _ _))
      refine le_trans (tail_translate hb hκ hmi L a x (j*R) (dvd_mul_left _ _)) ?_
      have ht : j*R ≤ denD L a := by
        rw [denD_eq]
        exact Nat.mul_le_mul_right _ (mem_range.mp hj).le
      gcongr
    rw [norm_sub_rev] at hg₂
    exact le_trans (norm_le_norm_add_norm_sub _ _) (add_le_add hg₁ hg₂)
  have h₂ : (𝔼 x, 𝔼 j ∈ range a, f (x+↑(j*R:ℕ))) = 𝔼 x, f x := by
    rw [expect_comm]
    simp_rw [translate _ f]
    exact expect_const (nonempty_range_iff.mpr ha.ne') _
  change ‖𝔼 x, f x‖ ≤ _
  rw [← h₂]
  exact av_le univ_nonempty fun x _ => h₁ x

def crtLoss (l A H : ℕ) (κ : ℝ) : ℝ :=
  ((1+(2:ℝ)^l) * (2*A:ℝ)^(2^l) + H/A) * κ

theorem split_high {A H l : ℕ} {D : ℝ} {V w : ℕ → ZMod N → ℂ}
    (hV : Lines (ZMod N) l V)
    (hκ : 0 ≤ κ) (hh : 0 < H) (hb : boxSupport A w)
    (hm : ∀ a, mild a κ (w a)) (hp : ∀ a, ¬a.Prime → ∀ x, w a x = 0)
    (hd : 16 ≤ D) (hA : D^(4^l) ≤ A)
    (hc : crtLoss l A H κ < 1 / D^(4^l)) :
    size A (fun a x => V a x * highPart H (w a) x) < 1/D := by
  let P := fun a : ℕ => a.Prime ∧ A ≤ a ∧ a < 2*A
  let F := fun a => highPart H (w a)
  have hF (a : ℕ) (h : ¬P a) (x : ZMod N) : F a x = 0 := by
    have hz : ∀ x, w a x = 0 := by
      by_cases h₁ : a.Prime
      · exact hb.2 a (by unfold P at h; by_contra! h'; exact h ⟨h₁,h'.1,h'.2⟩)
      · exact hp a h₁
    simp [F,highPart,shortAv,hz]
  have hF' : boxSupport A F :=
    ⟨fun _ _ => high_bound (hb.1 _) _ _,fun a ha => hF a (by unfold P; omega)⟩
  have hD : 0 < D := by linarith
  have hA' : 0 < (A:ℝ) := lt_of_lt_of_le (by positivity) hA
  by_contra! h
  obtain ⟨L,hL,hS,hc'⟩ := eliminate hV false hd hA hF' h
  apply hc.not_ge
  refine hc'.trans (expect_le (nonempty_range_iff.mpr (by
    have : 0 < A := by exact_mod_cast hA'
    omega)) ?_)
  intro a _
  by_cases hz : ∀ x, chain L F a x = 0
  · rw [expect_eq_zero (fun x _ => hz x),norm_zero]
    unfold crtLoss
    positivity
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have hg := chain_good hF hx
  obtain ⟨hpr,ha₁,_⟩ := hg.origin
  have hcop := tail_coprime hpr ha₁ (fun u hu => (hS u hu).1)
    (hg.mono (fun _ h => h.2.2))
  refine (crt_raw hκ hh hF' hm (fun _ => rfl) L hpr.pos hcop).trans ?_
  have hbd := denD_bound L hg.top.2.2.le
  have htl : tailD L a ≤ denD L a := by rw [denD_eq]; exact Nat.le_mul_of_pos_left _ hpr.pos
  rw [hL] at hbd ⊢
  have hd₁ : (denD L a:ℝ) ≤ (2*A:ℝ)^(2^l) := by exact_mod_cast hbd
  have hd₂ : (tailD L a:ℝ) ≤ (2*A:ℝ)^(2^l) := by exact_mod_cast htl.trans hbd
  have h₃ : (H:ℝ)/a ≤ (H:ℝ)/A :=
    div_le_div_of_nonneg_left (by positivity) hA' (by exact_mod_cast ha₁)
  calc
    _ ≤ ((2*A:ℝ)^(2^l)+H/A)*κ + 2^l * ((2*A:ℝ)^(2^l)*κ) := by gcongr
    _ = _ := by unfold crtLoss; ring

theorem smooth_corr {N H : ℕ} [NeZero N] {g w : ZMod N → ℂ}
    (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, g x * shortAv H w x‖^2 ≤ 𝔼 x, ‖shortAv H g (x-↑H+1)‖^2 := by
  have he (x : ZMod N) :
      (𝔼 i ∈ range H, g (x-i)) = shortAv H g (x-↑H+1) := by
    refine expect_bij' (fun i _ => H-1-i) (fun i _ => H-1-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      have h := mem_range.mp hi
      have h₁ : H = (H-1-i)+i+1 := by omega
      have h₂ : (H:ZMod N) = ((H-1-i:ℕ):ZMod N)+i+1 := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:ZMod N)) h₁
      congr 1
      rw [h₂]
      abel
  have eq : (𝔼 x, g x * shortAv H w x) = 𝔼 x, w x * (𝔼 i ∈ range H, g (x-i)) := by
    simp only [shortAv,mul_expect]
    rw [expect_comm,expect_comm univ (range H)]
    refine expect_congr rfl (fun i _ => Fintype.expect_equiv (Equiv.addRight (i:ZMod N)) _ _ ?_)
    intro x
    simp only [Equiv.coe_addRight,add_sub_cancel_right,mul_comm]
  rw [eq]
  simp_rw [he]
  exact cs_weight univ _ _ (fun x _ => hw x)

end OGPWindow.High
