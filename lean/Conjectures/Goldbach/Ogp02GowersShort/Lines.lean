import Conjectures.Goldbach.Ogp02GowersShort.Average

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G]

inductive Lines (G : Type) [AddCommGroup G] : ℕ → (ℕ → G → ℂ) → Prop
  | nil : Lines G 0 (fun _ _ => 1)
  | cons {l : ℕ} {v : ℕ → G → ℂ} (t : G) (g : G → ℂ) (hb : ∀ x, ‖g x‖ ≤ 1)
      (hv : Lines G l v) : Lines G (l+1) (fun a x => g (x+a • t) * v a x)

def diff (u : ℕ × G) (W : ℕ → G → ℂ) (a : ℕ) (x : G) :=
  W a x * star (W (a+u.1) (x+u.2))

def chain : List (ℕ × G) → (ℕ → G → ℂ) → ℕ → G → ℂ
  | [], W => W
  | u::L, W => diff u (chain L W)

def boxSupport (A : ℕ) (W : ℕ → G → ℂ) : Prop :=
  (∀ a x, ‖W a x‖ ≤ 1) ∧ ∀ a, a < A ∨ 2*A ≤ a → ∀ x, W a x = 0

def size [Fintype G] (A : ℕ) (W : ℕ → G → ℂ) :=
  𝔼 a ∈ range (2*A), ‖𝔼 x, W a x‖

def steps (A : ℕ) (D : ℝ) (wide : Bool) (L : List (ℕ × G)) : Prop :=
  ∀ u ∈ L, 0 < u.1 ∧ u.1 ≤ A ∧
    (if wide then (A : ℝ) ≤ D * u.1 else (u.1 : ℝ) ≤ D)

omit [AddCommGroup G] in
theorem steps.mono {A : ℕ} {D E : ℝ} {wide : Bool} {L : List (ℕ × G)}
    (h : steps A D wide L) (he : D ≤ E) : steps A E wide L := by
  intro u hu
  obtain ⟨hp,ha,hd⟩ := h u hu
  refine ⟨hp,ha,?_⟩
  cases wide <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hd ⊢
  · exact hd.trans he
  · exact hd.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem boxSupport.difference {A : ℕ} {W : ℕ → G → ℂ} (h : boxSupport A W) (u : ℕ × G) :
    boxSupport A (diff u W) := by
  constructor
  · intro a x
    exact bound_mul (h.1 a x) (by rw [norm_star]; exact h.1 _ _)
  · intro a ha x
    rw [diff,h.2 a ha,zero_mul]

theorem boxSupport.chain {A : ℕ} {W : ℕ → G → ℂ} (h : boxSupport A W) (L : List (ℕ × G)) :
    boxSupport A (High.chain L W) := by
  induction L with
  | nil => exact h
  | cons u _ ih => exact ih.difference u

theorem diff_mul (u : ℕ × G) (V W : ℕ → G → ℂ) (a : ℕ) (x : G) :
    diff u (fun i y => V i y * W i y) a x = diff u V a x * diff u W a x := by
  simp only [diff,star_mul]
  ring

theorem Lines.bound {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) (a : ℕ) (x : G) :
    ‖v a x‖ ≤ 1 := by
  induction h with
  | nil => simp
  | cons _ _ hg _ ih => exact bound_mul (hg _) ih

theorem Lines.difference {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) (u : ℕ × G) :
    Lines G l (diff u v) := by
  induction h with
  | nil =>
    unfold diff
    simp only [star_one,mul_one]
    exact Lines.nil
  | @cons l v t g hg hv ih =>
    have he : diff u (fun a x => g (x+a • t) * v a x) =
        fun a x => (g (x+a • t) * star (g (x+a • t+(u.2+u.1 • t)))) * diff u v a x := by
      ext a x
      rw [diff_mul]
      simp only [diff,add_smul]
      rw [show x+u.2+(a • t+u.1 • t) = x+a • t+(u.2+u.1 • t) by abel]
    rw [he]
    exact Lines.cons t (fun y => g y * star (g (y+(u.2+u.1 • t))))
      (fun _ => bound_mul (hg _) (by rw [norm_star]; exact hg _)) ih

theorem Lines.mul {l k : ℕ} {v w : ℕ → G → ℂ} (h : Lines G l v) (h' : Lines G k w) :
    Lines G (l+k) (fun a x => v a x * w a x) := by
  induction h with
  | nil => simpa
  | @cons l v t g hg hv ih =>
    simp only [Nat.succ_add,mul_assoc]
    exact Lines.cons t g hg ih

theorem Lines.conj {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) :
    Lines G l (fun a x => star (v a x)) := by
  induction h with
  | nil => simp only [star_one]; exact Lines.nil
  | cons t g hg _ ih =>
    simp only [star_mul']
    exact Lines.cons t (fun y => star (g y)) (fun _ => by rw [norm_star]; exact hg _) ih

theorem Lines.add_step {l : ℕ} {v : ℕ → G → ℂ} (h : Lines G l v) (s : G) :
    Lines G l (fun a x => v a (x+a • s)) := by
  induction h with
  | nil => exact Lines.nil
  | cons t g hg _ ih =>
    simp only [add_assoc,← smul_add]
    exact Lines.cons (s+t) g hg ih

variable [Fintype G]

theorem drop_core {A K R : ℕ} {δ : ℝ} (hk : 0 < K) (hK : 1/K < δ^2/2)
    (hs : K*R ≤ A) (g : G → ℂ) (t : G) (W : ℕ → G → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hw : boxSupport A W) (hδ : 0 ≤ δ)
    (h : δ ≤ size A (fun a x => g (x+a • t) * W a x)) :
    ∃ d : ℕ, R ≤ d ∧ d ≤ K*R ∧ δ^2/2 ≤ size A (diff (d,- (d • t)) W) := by
  let S := range (2*A)
  obtain ⟨u,hu,he⟩ := abs_mean S (fun a => 𝔼 x, g (x+a • t) * W a x)
  let U := fun a (x : G) => u a * W a (x-a • t)
  let E := fun a => 𝔼 x, g x * U a x
  have heq (a : ℕ) : u a * (𝔼 x, g (x+a • t) * W a x) = E a := by
    rw [mul_expect]
    change _ = 𝔼 x, g x * (u a * W a (x-a • t))
    refine Fintype.expect_equiv (Equiv.addRight (a • t)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right]
    ring
  have hz (a : ℕ) (ha : a < A ∨ 2*A ≤ a) : E a = 0 :=
    expect_eq_zero fun _ _ => by simp [U,hw.2 a ha]
  simp_rw [heq] at he
  let T := S ×ˢ (univ : Finset G)
  let w : ℕ → ℕ × G → ℂ := fun i ax => U (ax.1+i*R) ax.2
  let G₀ : ℕ × G → ℂ := fun ax => g ax.2
  have hb (i : ℕ) (ax : ℕ × G) : ‖w i ax‖ ≤ 1 :=
    bound_mul (hu _) (hw.1 _ _)
  have hend : δ ≤ ‖𝔼 j ∈ range K, 𝔼 ax ∈ T, G₀ ax * w j ax‖ := by
    have haux (j) (hj : j ∈ range K) :
        (𝔼 ax ∈ T, G₀ ax * w j ax) = 𝔼 a ∈ S, E a := by
      have hl := (Nat.mul_le_mul_right R (mem_range.mp hj).le).trans hs
      rw [expect_product]
      exact av_shift_nat hl E hz
    rw [expect_congr rfl haux,expect_const (nonempty_range_iff.mpr hk.ne'),← he]
    exact h
  obtain ⟨i,j,hij,hj,hl⟩ := av_vdc hk hK G₀ w (fun _ _ => hg _) hb hδ hend
  let d := (j-i)*R
  have hd : R ≤ d := Nat.le_mul_of_pos_left R (by omega)
  have hd' : d ≤ K*R := Nat.mul_le_mul_right R (by omega)
  refine ⟨d,hd,hd',hl.trans ?_⟩
  let v := diff (d,- (d • t)) W
  have hi : i*R ≤ A := (Nat.mul_le_mul_right R (by omega : i ≤ K)).trans hs
  have hv : (𝔼 a ∈ S, ‖𝔼 x, v (a+i*R) x‖) = size A v :=
    av_shift_nat hi (fun a => ‖𝔼 x, v a x‖) (fun a ha => by
      simp [v,(hw.difference (d,-(d • t))).2 a ha])
  change _ ≤ size A v
  rw [← hv,expect_product]
  refine (tri _ _).trans (expect_le_expect fun a _ => ?_)
  have hji : a+j*R = a+i*R+d := by
    rw [show d = j*R-i*R by unfold d; rw [Nat.sub_mul]]
    have := Nat.mul_le_mul_right R hij.le
    omega
  have hc : (𝔼 x : G, w i (a,x) * star (w j (a,x))) =
      (u (a+i*R) * star (u (a+j*R))) * (𝔼 x, v (a+i*R) x) := by
    rw [mul_expect]
    refine Fintype.expect_equiv (Equiv.subRight ((a+i*R) • t)) _ _ fun x => ?_
    simp only [w,U,v,diff,hji,Equiv.subRight_apply,star_mul]
    rw [add_smul (a+i*R) d, show x - ((a+i*R) • t + d • t) =
      x - (a+i*R) • t + -(d • t) by abel]
    ring
  rw [hc,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bound_mul (hu _) (by rw [norm_star]; exact hu _))

theorem stride {D : ℝ} {A : ℕ} (hd : 16 ≤ D) (ha : D^4 ≤ A) (wide : Bool) :
    ∃ K R : ℕ, 0 < K ∧ 1 / (K:ℝ) < (1/D)^2/2 ∧ 0 < R ∧ K*R ≤ A ∧
      ∀ d : ℕ, R ≤ d → d ≤ K*R → (if wide then (A:ℝ) ≤ D^4*d else (d:ℝ) ≤ D^4) := by
  have hp : 0 < D := by linarith
  let K := ⌊D^3⌋₊
  have hK : (K : ℝ) ≤ D^3 := Nat.floor_le (by positivity)
  have hk : 2*D^2 < K := by
    have ht : D^3 < (K : ℝ)+1 := Nat.lt_floor_add_one _
    have : 1 ≤ D^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have hk0 : 0 < (K:ℝ) := lt_trans (by positivity) hk
  have hk' : 0 < K := by exact_mod_cast hk0
  have hd4 : 2 * (K:ℝ) ≤ D^4 := by
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D^3)]
  have hKA : K ≤ A := by exact_mod_cast (show (K:ℝ) ≤ A by linarith)
  refine ⟨K,if wide then A/K else 1,hk',?_,?_,?_,?_⟩
  · rw [div_pow,one_pow,div_div,one_div_lt_one_div hk0 (by positivity)]
    linarith
  · split
    · exact Nat.div_pos hKA hk'
    · exact Nat.one_pos
  · split
    · exact Nat.mul_div_le _ _
    · simpa
  intro d hd₁ hd₂
  cases wide <;> simp only [Bool.false_eq_true,ite_false,ite_true,mul_one] at *
  · have h' : (d:ℝ) ≤ K := by exact_mod_cast hd₂
    linarith
  · have h₁ := Nat.mod_add_div A K
    have h₂ := Nat.mod_lt A hk'
    have h₃ : K ≤ K*d := Nat.le_mul_of_pos_right _ ((Nat.div_pos hKA hk').trans_le hd₁)
    have h₄ := Nat.mul_le_mul_left K hd₁
    have ha' : A ≤ 2*K*d := by nlinarith
    exact le_trans (by exact_mod_cast ha') (mul_le_mul_of_nonneg_right hd4 (by positivity))

omit [Fintype G] in
theorem chain_append (L M : List (ℕ × G)) (W : ℕ → G → ℂ) :
    chain (L++M) W = chain L (chain M W) := by
  induction L with
  | nil => rfl
  | cons u L ih => simp only [List.cons_append,chain,ih]

theorem eliminate {l : ℕ} {V : ℕ → G → ℂ} (hV : Lines G l V)
    (wide : Bool) {A : ℕ} {D : ℝ} {W : ℕ → G → ℂ}
    (hd : 16 ≤ D) (ha : D^(4^l) ≤ A) (hw : boxSupport A W)
    (hl : 1/D ≤ size A (fun a x => V a x * W a x)) :
    ∃ L : List (ℕ × G), L.length = l ∧ steps A (D^(4^l)) wide L ∧
        1 / D^(4^l) ≤ size A (chain L W) := by
  induction l generalizing A D V W with
  | zero =>
    cases hV
    refine ⟨[],rfl,(fun _ hu => by simp at hu),?_⟩
    simpa only [one_mul,pow_zero,pow_one,chain] using hl
  | succ l ih =>
    cases hV with
    | @cons _ v t g hg hv =>
      have hp : 0 < D := by linarith
      have h4 : 16 ≤ D^4 := by
        have : (16:ℝ)^4 ≤ D^4 := by gcongr
        linarith
      have he : D^(4^(l+1)) = (D^4)^(4^l) := by rw [← pow_mul,pow_succ',mul_comm]
      rw [he] at ha ⊢
      have hmono : D^4 ≤ (D^4)^(4^l) :=
        le_self_pow₀ (by linarith) (by positivity)
      obtain ⟨K,R,hk,hK,hr,hs,hstep⟩ := stride hd (hmono.trans ha) wide
      let F := fun a x => v a x * W a x
      have hf : boxSupport A F :=
        ⟨fun _ _ => bound_mul (hv.bound _ _) (hw.1 _ _), fun a ha x => by
          simp only [F,hw.2 a ha,mul_zero]⟩
      simp only [mul_assoc] at hl
      obtain ⟨d,hd₁,hd₂,hl'⟩ := drop_core hk hK hs g t F hg hf (by positivity) hl
      let u := (d,-(d • t))
      have hb : 1/D^4 ≤ size A (fun a x => diff u v a x * diff u W a x) := by
        refine le_trans (b := (1/D)^2/2) ?_ ?_
        · rw [div_pow,one_pow,div_div,one_div_le_one_div (by positivity) (by positivity)]
          have hh : 2 ≤ D^2 := by nlinarith
          linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D)]
        · have eq : diff u F = (fun a x => diff u v a x * diff u W a x) :=
            funext fun a => funext fun x => diff_mul u v W a x
          rw [← eq]
          exact hl'
      obtain ⟨L,hL,hS,hc⟩ := ih (hv.difference u) h4 ha (hw.difference u) hb
      refine ⟨L++[u],by simp [hL],?_,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact hS z hz
        · obtain rfl := List.mem_singleton.mp hz
          have h₁ : steps A (D^4) wide [u] := by
            intro z hz
            obtain rfl := List.mem_singleton.mp hz
            exact ⟨hr.trans_le hd₁,hd₂.trans hs,hstep d hd₁ hd₂⟩
          exact h₁.mono hmono _ (List.mem_singleton_self _)
      · rw [chain_append]
        exact hc

end OGPWindow.High
