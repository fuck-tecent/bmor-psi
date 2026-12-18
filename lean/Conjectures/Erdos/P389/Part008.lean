import Conjectures.Erdos.P389.Part007


                   
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι τ U Q : Type} {D M N : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_reduce (ι τ : Type) (D M N : ℕ) :
    ((τ → Fin M) × (ι → τ → Fin N) × (ι → τ → Fin N)) →
      ((τ → ZMod D) × (ι → τ → ZMod D) × (ι → τ → ZMod D)) :=
  Prod.map (fun b t => ((b t).val : ZMod D)) (Prod.map
    (fun x i t => ((x i t).val : ZMod D)) (fun y i t => ((y i t).val : ZMod D)))

variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

                                                                           
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_dim (ι τ : Type) [Fintype ι] [Fintype τ] : ℕ :=
  Fintype.card τ + (Fintype.card ι * Fintype.card τ + Fintype.card ι * Fintype.card τ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_reduce_error [NeZero D] [NeZero M] [NeZero N] {δ : ℝ}
    (hm : (D:ℝ) / M ≤ δ) (hn : (D:ℝ) / N ≤ δ)
    (p : (τ → ZMod D) × (ι → τ → ZMod D) × (ι → τ → ZMod D)) :
    |e396_grid_density (e396_grid_reduce ι τ D M N) p - 1| ≤
      (1+δ)^e396_grid_dim ι τ - 1 := by
  let f (z : Fin M) := (z.val : ZMod D)
  let g (z : Fin N) := (z.val : ZMod D)
  have hf : ∀ t, |e396_grid_density f t - 1| ≤ (1+δ)^1 - 1 := by
    intro t
    rw [pow_one, add_comm, add_sub_cancel_right]
    exact (e396_grid_reduction_error t).trans hm
  have hg : ∀ t, |e396_grid_density g t - 1| ≤ (1+δ)^1 - 1 := by
    intro t
    rw [pow_one, add_comm, add_sub_cancel_right]
    exact (e396_grid_reduction_error t).trans hn
  have hb := e396_grid_density_pi_error (T := τ) hf
  have hx := e396_grid_density_pi_error (T := ι) (e396_grid_density_pi_error (T := τ) hg)
  simpa only [e396_grid_dim, mul_one, comp_def, e396_grid_reduce, f, g] using e396_grid_density_prod_error hb
    (e396_grid_density_prod_error hx hx) p

                                                                          
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_interval (ι : Type) [Fintype ι] (M N : ℕ)
    (d : Q → ℕ) [∀ q, NeZero (d q)] (r : ∀ q, τ → ZMod (d q)) (q : Q)
    (b : τ → Fin M) (x : ι → τ → Fin N) : ℝ :=
  e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q)) + ∑ i, ((x i t).val : ZMod (d q)))

variable {d : Q → ℕ} [∀ q, NeZero (d q)]

omit [∀ q, NeZero (d q)] [DecidableEq τ] [Fintype τ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_reduce_corner (v : U → Finset ι) (σ : U → Q)
    (hm : ∀ u, d (σ u) ∣ D)
    (z : (τ → Fin M) × (ι → τ → Fin N) × (ι → τ → Fin N)) (u : U) :
    e396_grid_map τ v d σ hm (e396_grid_reduce ι τ D M N z) u =
      fun t => ((z.1 t).val : ZMod (d (σ u))) + ∑ i,
        ((e396_box_corner z.2.1 z.2.2 (v u) i t).val : ZMod (d (σ u))) := by
  funext t
  simp only [e396_grid_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e396_grid_reduce, Prod.map,
    map_add, map_natCast, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ v u <;> simp [e396_box_corner, hi]

variable [Fintype U]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_eval_interval (a : U → Unit) (r : ∀ q, τ → ZMod (d q))
    (v : U → Finset ι) (σ : U → Q) (hm : ∀ u, d (σ u) ∣ D) (φ : ℝ → ℝ) :
    e396_grid_eval (fun _ : Unit => e396_grid_interval ι M N d r) a v σ φ =
      𝔼 z, φ (∏ u, e396_grid_weight (r (σ u))
        (e396_grid_map τ v d σ hm (e396_grid_reduce ι τ D M N z) u)) := by
  simp only [e396_grid_eval, ← univ_product_univ, Finset.expect_product,
    e396_grid_reduce_corner, e396_grid_interval]

end

section

variable {ι τ U Q : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype U] [Nonempty U] {M N P R : ℕ} [NeZero M] [NeZero N]
  {d : Q → ℕ} [∀ q, NeZero (d q)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_interval_moment (a : U → Unit) (r : ∀ q, τ → ZMod (d q))
    {v : U → Finset ι} (hv : Injective v) (hd : ∀ q, (d q).Prime) (hi : Injective d)
    {σ : U → Q} (hσ : e396_grid_two σ) (hP : 0 < P) (hmax : ∀ q, d q ≤ P)
    (hR : Fintype.card U ≤ R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ((P^R:ℕ):ℝ) / M ≤ δ) (hn : ((P^R:ℕ):ℝ) / N ≤ δ) :
    |e396_grid_eval (fun _ : Unit => e396_grid_interval ι M N d r) a v σ id| ≤
        ((1+δ)^e396_grid_dim ι τ - 1) * 2^R ∧
    e396_grid_eval (fun _ : Unit => e396_grid_interval ι M N d r) a v σ abs ≤
        (1+δ)^e396_grid_dim ι τ * 2^R := by
  let D := e396_grid_modulus d σ
  have : NeZero D := ⟨(e396_grid_modulus_pos hd σ).ne'⟩
  have hD : (D:ℝ) ≤ ((P^R:ℕ):ℝ) := by
    exact_mod_cast e396_grid_modulus_le hP hmax σ hR
  have h₁ := (div_le_div_of_nonneg_right hD (Nat.cast_nonneg M)).trans hm
  have h₂ := (div_le_div_of_nonneg_right hD (Nat.cast_nonneg N)).trans hn
  have hden := e396_grid_reduce_error (ι := ι) (τ := τ) h₁ h₂
  have hdiv : ∀ u, d (σ u) ∣ D := e396_grid_modulus_dvd d σ
  let G (z : (τ → ZMod D) × (ι → τ → ZMod D) × (ι → τ → ZMod D)) :=
    ∏ u, e396_grid_weight (r (σ u)) (e396_grid_map τ v d σ hdiv z u)
  have he : (𝔼 z, G z) = 0 := e396_grid_exact_weight hv hd hi hσ hdiv r
  have hb : (𝔼 z, |G z|) ≤ 2^R :=
    (e396_grid_exact_weight_abs hv hd hi hσ hdiv r).trans
      (pow_le_pow_right₀ (by norm_num) hR)
  have hpos : 0 ≤ (1+δ)^e396_grid_dim ι τ - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith))
  rw [e396_grid_eval_interval a r v σ hdiv, e396_grid_eval_interval a r v σ hdiv]
  constructor
  · have H := e396_grid_density_test hden G
    rw [he, sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left hb hpos)
  · have H := e396_grid_density_test hden (fun y => |G y|)
    simp only [abs_abs] at H
    refine le_trans (sub_le_iff_le_add.mp ((le_abs_self _).trans H)) ?_
    calc
      _ ≤ ((1+δ)^e396_grid_dim ι τ - 1) * 2^R + 2^R :=
        (add_le_add) (mul_le_mul_of_nonneg_left hb hpos) hb
      _ = _ := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_interval_regular {S : Finset ι} (r : ∀ q, τ → ZMod (d q))
    (hd : ∀ q, (d q).Prime) (hi : Injective d) (hP : 0 < P) (hmax : ∀ q, d q ≤ P)
    (hR : 2^S.card ≤ R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ((P^R:ℕ):ℝ) / M ≤ δ) (hn : ((P^R:ℕ):ℝ) / N ≤ δ) :
    e396_grid_regular S (fun _ : Unit => e396_grid_interval ι M N d r)
      (((1+δ)^e396_grid_dim ι τ - 1) * 2^R) ((1+δ)^e396_grid_dim ι τ * 2^R) := by
  intro U _ _ a v hv ha σ
  have hv' : Injective v := fun _ _ he => ha (Prod.ext (Subsingleton.elim _ _) he)
  have hR' := (e396_grid_slots_le hv hv').trans hR
  exact ⟨fun hσ => (e396_grid_interval_moment a r hv' hd hi
    (e396_grid_two_of_injective hσ) hP hmax hR' hδ hm hn).1,
    fun hσ => (e396_grid_interval_moment a r hv' hd hi hσ hP hmax hR' hδ hm hn).2⟩

end

section

variable {ι τ Q J β : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype Q] {M N P R : ℕ} [NeZero M] [NeZero N]
  {d : Q → ℕ} [∀ q, NeZero (d q)]

                                                                             
                                                                            
                                                                            
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_interval_cs [Fintype β] [Nonempty β] {S : Finset ι} (hS : S.Nonempty)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) (r : ∀ q, τ → ZMod (d q))
    (hd : ∀ q, (d q).Prime) (hi : Injective d) (hP : 0 < P) (hmax : ∀ q, d q ≤ P)
    (hR : 2^S.card ≤ R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ((P^R:ℕ):ℝ) / M ≤ δ) (hn : ((P^R:ℕ):ℝ) / N ≤ δ)
    (D : Finset J) (G : β → (τ → Fin M) → J → (ι → τ → Fin N) → ℝ)
    (hb : ∀ z b j, j ∈ D → ∀ x, |G z b j x| ≤ 1)
    (ho : ∀ z b j, j ∈ D → ∃ i ∈ S, ∀ x t, G z b j (update x i t) = G z b j x) :
    ∑ q, w q * |𝔼 z, 𝔼 b, 𝔼 x,
        e396_grid_interval ι M N d r q b x * ∏ j ∈ D, G z b j x| ≤
      e396_grid_error ((1+δ)^e396_grid_dim ι τ * 2^R) ρ
        (((1+δ)^e396_grid_dim ι τ - 1) * 2^R) S.card 1 := by
  let T (q : Q) (z : β) := 𝔼 b, 𝔼 x,
    e396_grid_interval ι M N d r q b x * ∏ j ∈ D, G z b j x
  have hh := e396_grid_interval_regular r hd hi hP hmax hR hδ hm hn
  have hε : 0 ≤ ((1+δ)^e396_grid_dim ι τ - 1) * 2^R :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)
  have hB : 0 ≤ (1+δ)^e396_grid_dim ι τ * 2^R := by positivity
  calc
    _ ≤ 𝔼 z, ∑ q, w q * |T q z| := by
      rw [expect_sum_comm]
      apply Finset.sum_le_sum
      intro q _
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (abs_expect_le _ _) (hw q)
    _ ≤ _ := Finset.expect_le univ_nonempty (fun z _ =>
      e396_grid_abs_cs_family hS hw hs hρ hε hB hh D (G z) (hb z) (ho z))

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_error_joint (k a : ℕ) {X : Type} [TopologicalSpace X]
    {B ρ ε : X → ℝ} (hB : Continuous B) (hρ : Continuous ρ) (hε : Continuous ε) :
    Continuous (fun x => e396_grid_error (B x) (ρ x) (ε x) k a) := by
  induction k generalizing a with
  | zero => exact hε
  | succ k ih =>
    simp only [e396_grid_error]
    exact ((ih (a+a)).add ((continuous_const.mul hρ).mul hB)).sqrt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_interval_error_limit (k R m : ℕ) :
    Filter.Tendsto (fun z : ℝ × ℝ => e396_grid_error ((1+z.1)^m * 2^R) z.2
        (((1+z.1)^m - 1) * 2^R) k 1)
      (nhds (0,0)) (nhds 0) := by
  have h := e396_grid_error_joint k 1
    (B := fun z : ℝ × ℝ => (1+z.1)^m * 2^R) (ρ := fun z => z.2)
    (ε := fun z => ((1+z.1)^m - 1) * 2^R) (by fun_prop) continuous_snd (by fun_prop)
  simpa only [add_zero, one_pow, sub_self, zero_mul, e396_grid_error_zero] using
    h.tendsto (0,0)
end

                  
section
open Finset Function
open scoped BigOperators Classical

section

variable {X Y T : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype T] [Nonempty T]

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_transfer_nonneg {e : T → X → Y} (he : ∀ t, Injective (e t))
    {f : X → ℝ} {g : T → Y → ℝ} (hg : ∀ t y, 0 ≤ g t y)
    (h : ∀ t x, g t (e t x) = f x) :
    (𝔼 x, f x) ≤ (Fintype.card Y:ℝ) / Fintype.card X * 𝔼 y, 𝔼 t, g t y := by
  rw [Finset.expect_comm, Finset.mul_expect]
  refine Finset.le_expect univ_nonempty ?_
  intro t _
  have hx : ∑ x, f x ≤ ∑ y, g t y :=
    sum_le_sum_of_injOn (e t) (he t).injOn (subset_univ _)
      (fun x _ => (h t x).ge) (fun y _ _ => hg t y)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine (div_le_div_of_nonneg_right hx (Nat.cast_nonneg (Fintype.card X))).trans_eq ?_
  have hn : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  field_simp

                                                                              
                                                                                 
                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_transfer {e : T → X → Y} (he : ∀ t, Injective (e t))
    {F f : X → ℝ} {G g : T → Y → ℝ} (hg : ∀ t y, |G t y| ≤ g t y + 2)
    (hF : ∀ t x, G t (e t x) = F x) (hf : ∀ t x, g t (e t x) = f x)
    {c : ℝ} (hc : c = (Fintype.card Y:ℝ) / Fintype.card X) :
    |𝔼 x, F x| ≤ c * |𝔼 y, 𝔼 t, G t y| + c * |𝔼 y, 𝔼 t, g t y| +
      |𝔼 x, f x| + 2 * (c-1) := by
  have hc' : 0 ≤ c := by rw [hc]; positivity
  have h₁ := e396_grid_transfer_nonneg he
    (f := fun x => f x + 2 + F x) (g := fun t y => g t y + 2 + G t y)
    (fun t y => by linarith [(abs_le.mp (hg t y)).1]) (by intro t x; rw [hf, hF])
  have h₂ := e396_grid_transfer_nonneg he
    (f := fun x => f x + 2 - F x) (g := fun t y => g t y + 2 - G t y)
    (fun t y => by linarith [(abs_le.mp (hg t y)).2]) (by intro t x; rw [hf, hF])
  simp only [← hc, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const] at h₁ h₂
  have hG := mul_le_mul_of_nonneg_left (le_abs_self (𝔼 y, 𝔼 t, G t y)) hc'
  have hG' := mul_le_mul_of_nonneg_left (neg_le_abs (𝔼 y, 𝔼 t, G t y)) hc'
  have hg' := mul_le_mul_of_nonneg_left (le_abs_self (𝔼 y, 𝔼 t, g t y)) hc'
  have hf' := neg_le_abs (𝔼 x, f x)
  rw [abs_le]
  constructor <;> linarith

end

section

variable {τ : Type} [Fintype τ] [DecidableEq τ] {M D : ℕ} [NeZero M] [NeZero D]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_base_mean {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : (D:ℝ) / M ≤ δ) (r : τ → ZMod D) :
    |𝔼 b : τ → Fin M, e396_grid_weight r (fun t => ((b t).val : ZMod D))| ≤
      ((1+δ)^Fintype.card τ - 1) * 2 := by
  let f (z : Fin M) := (z.val : ZMod D)
  have hf : ∀ t, |e396_grid_density f t - 1| ≤ (1+δ)^1 - 1 := by
    intro t
    rw [pow_one, add_comm, add_sub_cancel_right]
    exact (e396_grid_reduction_error t).trans hm
  have hh := e396_grid_density_test (e396_grid_density_pi_error (T := τ) hf) (e396_grid_weight r)
  rw [e396_grid_weight_mean, sub_zero, mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (e396_grid_weight_abs r)
    (sub_nonneg.mpr (one_le_pow₀ (by linarith))))

end
end

              
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι κ τ J : Type} {L C : κ → ℕ} {M N : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_vec (x : τ → Fin N) : τ → ℤ := fun t => (x t).val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_vec_inj : Injective (e396_grid_vec (N := N) (τ := τ)) := by
  intro x y he
  funext t
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun he t)

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_shift_le (y : ι → τ → Fin N) (t : τ) :
    (∑ i, (y i t).val) ≤ Fintype.card ι * N := by
  simpa only [card_univ, smul_eq_mul] using
    Finset.sum_le_card_nsmul univ (fun i => (y i t).val) N (fun i _ => (y i t).isLt.le)

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pad_base (y : ι → τ → Fin N) (b : τ → Fin M) : τ → Fin (M+Fintype.card ι*N) :=
  fun t => ⟨(b t).val + Fintype.card ι*N - ∑ i, (y i t).val, by
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.add_lt_add_right (b t).isLt _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_base_eq (y : ι → τ → Fin N) (b : τ → Fin M) (t : τ) :
    (e396_grid_pad_base y b t).val + ∑ i, (y i t).val = (b t).val + Fintype.card ι*N := by
  exact Nat.sub_add_cancel ((e396_grid_shift_le y t).trans (Nat.le_add_left _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_base_inj (y : ι → τ → Fin N) :
    Injective (e396_grid_pad_base (M := M) y) := by
  intro b c h
  funext t
  apply Fin.ext
  apply Nat.add_right_cancel (m := Fintype.card ι*N)
  rw [← e396_grid_pad_base_eq y b, ← e396_grid_pad_base_eq y c, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_base_z (y : ι → τ → Fin N) (b : τ → Fin M) :
    e396_grid_vec (e396_grid_pad_base y b) - (fun _ => ((Fintype.card ι*N:ℕ):ℤ)) +
      ∑ i, e396_grid_vec (y i) = e396_grid_vec b := by
  funext t
  have he : (((e396_grid_pad_base y b t).val:ℤ) + (∑ i, ((y i t).val:ℤ))) =
      (b t).val + ((Fintype.card ι*N:ℕ):ℤ) := by exact_mod_cast e396_grid_pad_base_eq y b t
  simp only [e396_grid_vec, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  linarith

omit [Fintype ι] in
                                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pad_aux (L : κ → ℕ) {A : κ → (τ → ℤ) →+ ℤ}
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a)
    (y : ι → τ → Fin N) (h : ∀ a, ι → Fin (L a)) :
    ∀ a, ι → Fin (L a + 2*C a) :=
  fun a i => ⟨((h a i).val + (C a:ℤ) + A a (e396_grid_vec (y i))).toNat, by
    have hu := (abs_le.mp (hC a (y i))).2
    have hl := (h a i).isLt
    omega⟩

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_aux_z {A : κ → (τ → ℤ) →+ ℤ}
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a)
    (y : ι → τ → Fin N) (h : ∀ a, ι → Fin (L a)) (a : κ) (i : ι) :
    ((e396_grid_pad_aux L hC y h a i).val:ℤ) =
      (h a i).val + (C a:ℤ) + A a (e396_grid_vec (y i)) := by
  have hl := (abs_le.mp (hC a (y i))).1
  apply Int.toNat_of_nonneg
  omega

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_aux_inj {A : κ → (τ → ℤ) →+ ℤ}
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a)
    (y : ι → τ → Fin N) : Injective (e396_grid_pad_aux L hC y) := by
  intro h h' he
  funext a i
  have h₀ := e396_grid_pad_aux_z hC y h a i
  rw [he, e396_grid_pad_aux_z] at h₀
  apply Fin.ext
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pad (M : ℕ) (L : κ → ℕ) {A : κ → (τ → ℤ) →+ ℤ}
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a)
    (y : ι → τ → Fin N) :=
  Prod.map (e396_grid_pad_base (M := M) y) (e396_grid_pad_aux L hC y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_inj {A : κ → (τ → ℤ) →+ ℤ}
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a)
    (y : ι → τ → Fin N) : Injective (e396_grid_pad M L hC y) := by
  intro p q he
  exact Prod.ext (e396_grid_pad_base_inj y (congrArg Prod.fst he))
    (e396_grid_pad_aux_inj hC y (congrArg Prod.snd he))

end

section

variable {ι κ τ J Q : Type} {L C : κ → ℕ} {M N : ℕ} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_interval [Fintype τ] [DecidableEq τ] {d : Q → ℕ}
    [∀ q, NeZero (d q)] (r : ∀ q, τ → ZMod (d q)) (q : Q)
    (y : ι → τ → Fin N) (b : τ → Fin M) :
    e396_grid_interval ι (M+Fintype.card ι*N) N d
        (fun q => r q + (fun _ => ((Fintype.card ι*N:ℕ) : ZMod (d q)))) q
        (e396_grid_pad_base y b) y =
      e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) := by
  have he : (fun t => ((e396_grid_pad_base y b t).val : ZMod (d q)) +
      ∑ i, ((y i t).val : ZMod (d q))) =
      (fun t => ((b t).val : ZMod (d q))) + (fun _ => ((Fintype.card ι*N:ℕ):ZMod (d q))) := by
    funext t
    rw [Pi.add_apply, ← Nat.cast_sum, ← Nat.cast_add, e396_grid_pad_base_eq, Nat.cast_add]
  simp only [e396_grid_interval, he, e396_grid_weight, add_left_inj]
  by_cases h : (fun t => ((b t).val : ZMod (d q))) = r q <;> simp [h]

variable [DecidableEq ι]

                                                                         
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_dual_arg (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
    (b : τ → Fin M) (h : ∀ a, ι → Fin (L a)) (j : J) : ℤ :=
  A (a j) (e396_grid_vec b) + ∑ i ∈ V j, ((h (a j) i).val:ℤ)

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_shift_arg (M : ℕ) (L C : κ → ℕ)
    (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
    (h : ∀ a, ι → Fin (L a + 2*C a)) (b : τ → Fin (M+Fintype.card ι*N))
    (j : J) (y : ι → τ → Fin N) : ℤ :=
  A (a j) (e396_grid_vec b - fun _ => ((Fintype.card ι*N:ℕ):ℤ)) +
    (∑ i ∈ (V j)ᶜ, A (a j) (e396_grid_vec (y i))) +
    ∑ i ∈ V j, (((h (a j) i).val:ℤ) - C (a j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_shift_omit (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
    (h : ∀ a, ι → Fin (L a + 2*C a)) (b : τ → Fin (M+Fintype.card ι*N))
    {j : J} {i : ι} (hi : i ∈ V j) (y : ι → τ → Fin N) (t : τ → Fin N) :
    e396_grid_shift_arg M L C A a V h b j (update y i t) =
      e396_grid_shift_arg M L C A a V h b j y := by
  unfold e396_grid_shift_arg
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  have hri : r ≠ i := fun e => (mem_compl.mp hr) (e ▸ hi)
  rw [update_of_ne hri]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_shift_eq (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a)
    (b : τ → Fin M) (h : ∀ a, ι → Fin (L a)) (j : J) (y : ι → τ → Fin N) :
    e396_grid_shift_arg M L C A a V (e396_grid_pad_aux L hC y h)
        (e396_grid_pad_base y b) j y = e396_grid_dual_arg A a V b h j := by
  have he := congrArg (A (a j)) (e396_grid_pad_base_z y b)
  rw [map_add, map_sum] at he
  unfold e396_grid_shift_arg e396_grid_dual_arg
  have hh : ∀ i, ((e396_grid_pad_aux L hC y h (a j) i).val:ℤ) - C (a j) =
      A (a j) (e396_grid_vec (y i)) + (h (a j) i).val := by
    intro i
    rw [e396_grid_pad_aux_z]
    ring
  simp only [hh, Finset.sum_add_distrib]
  rw [← he, ← Finset.sum_compl_add_sum (V j)
      (fun i => A (a j) (e396_grid_vec (y i)))]
  ring

end

section

variable {ι κ τ J Q : Type} {L C : κ → ℕ} {M N : ℕ}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_ratio (ι τ : Type) [Fintype ι] [Fintype τ]
    (M N : ℕ) (L C : κ → ℕ) : ℝ :=
  ((M+Fintype.card ι*N:ℕ):ℝ)^Fintype.card τ *
      (∏ a, ((L a + 2*C a:ℕ):ℝ)^Fintype.card ι) /
    ((M:ℝ)^Fintype.card τ * ∏ a, (L a:ℝ)^Fintype.card ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_ratio_card :
    e396_grid_ratio ι τ M N L C =
      (Fintype.card ((τ → Fin (M+Fintype.card ι*N)) × (∀ a, ι → Fin (L a+2*C a))):ℝ) /
      Fintype.card ((τ → Fin M) × (∀ a, ι → Fin (L a))) := by
  simp only [e396_grid_ratio, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    prod_const, card_univ, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_weight_majorant {X : Type} [Fintype X] (r x : X)
    {D : Finset J} {g : J → ℝ} (hb : ∀ j ∈ D, |g j| ≤ 1) :
    |e396_grid_weight r x * ∏ j ∈ D, g j| ≤ e396_grid_weight r x + 2 := by
  have hh : |∏ j ∈ D, g j| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hb
  have h : -1 ≤ e396_grid_weight r x := by
    unfold e396_grid_weight
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_dual (L : κ → ℕ) (D : Finset J)
    (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι) (f : J → ℤ → ℝ)
    (b : τ → Fin M) : ℝ :=
  𝔼 h : ∀ a, ι → Fin (L a), ∏ j ∈ D, f j (e396_grid_dual_arg A a V b h j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_bound [NeZero M] [NeZero N] [∀ a, NeZero (L a)]
    {d : Q → ℕ} [∀ q, NeZero (d q)] (r : ∀ q, τ → ZMod (d q)) (q : Q)
    (D : Finset J) (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
    (f : J → ℤ → ℝ) (hb : ∀ j ∈ D, ∀ n, |f j n| ≤ 1)
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a) :
    let c := e396_grid_ratio ι τ M N L C
    let W := e396_grid_interval ι (M+Fintype.card ι*N) N d
        (fun q => r q + (fun _ => ((Fintype.card ι*N:ℕ) : ZMod (d q)))) q
    let w (b : τ → Fin M) := e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q)))
    |𝔼 b, w b * e396_grid_dual L D A a V f b| ≤
      c * |𝔼 h, 𝔼 b, 𝔼 y, W b y * ∏ j ∈ D, f j (e396_grid_shift_arg M L C A a V h b j y)| +
      c * |𝔼 b, 𝔼 y, W b y| + |𝔼 b, w b| + 2 * (c-1) := by
  intro c W w
  have : NeZero (M + Fintype.card ι * N) := ⟨(Nat.add_pos_left (NeZero.pos M) _).ne'⟩
  have : ∀ j, NeZero (L j + 2*C j) :=
    fun j => ⟨(Nat.add_pos_left (NeZero.pos (L j)) _).ne'⟩
  let F (z : (τ → Fin M) × (∀ a, ι → Fin (L a))) :=
    w z.1 * ∏ j ∈ D, f j (e396_grid_dual_arg A a V z.1 z.2 j)
  let G (y : ι → τ → Fin N)
      (z : (τ → Fin (M+Fintype.card ι*N)) × (∀ a, ι → Fin (L a+2*C a))) :=
    W z.1 y * ∏ j ∈ D, f j (e396_grid_shift_arg M L C A a V z.2 z.1 j y)
  have he : ∀ y b, W (e396_grid_pad_base y b) y = w b :=
    fun y b => e396_grid_pad_interval r q y b
  have h := e396_grid_transfer (e := e396_grid_pad M L hC) (e396_grid_pad_inj hC)
    (F := F) (f := fun z => w z.1) (G := G) (g := fun y z => W z.1 y)
    (by intro y z; exact e396_grid_weight_majorant _ _ (fun j hj => hb j hj _))
    (by intro y z; simp only [e396_grid_pad, F, G, Prod.map, he, e396_grid_shift_eq])
    (by intro y z; exact he y z.1) (c := c) e396_grid_ratio_card
  simp only [← univ_product_univ, Finset.expect_product, Fintype.expect_const, F, G] at h
  rw [Finset.expect_comm univ univ (fun h b => 𝔼 y, W b y *
    ∏ j ∈ D, f j (e396_grid_shift_arg M L C A a V h b j y))]
  simpa only [e396_grid_dual, Finset.mul_expect] using h

end

section

variable {Q : Type} [Fintype Q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dual_assemble {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {T A B : Q → ℝ} {c U V : ℝ} (hc : 0 ≤ c)
    (hT : ∀ q, T q ≤ c*A q + c*B q + V + 2*(c-1))
    (hA : ∑ q, w q * A q ≤ U) (hB : ∑ q, w q * B q ≤ U) :
    ∑ q, w q * T q ≤ 2*c*U + V + 2*(c-1) := by
  refine (sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hT q) (hw q))).trans ?_
  calc
    _ = c * (∑ q, w q * A q) + c * (∑ q, w q * B q) + V + 2*(c-1) := by
      simp only [mul_add, mul_left_comm (w _) c, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hA hc, mul_le_mul_of_nonneg_left hB hc]

end

section

variable {ι κ τ J Q : Type} {L C : κ → ℕ} {M N P R : ℕ}
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] [Fintype Q] [NeZero M] [NeZero N] [∀ a, NeZero (L a)]

                                                                             
                                                                               
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dual_bound {d : Q → ℕ} [∀ q, NeZero (d q)]
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) (r : ∀ q, τ → ZMod (d q))
    (hd : ∀ q, (d q).Prime) (hi : Injective d) (hP : 0 < P) (hmax : ∀ q, d q ≤ P)
    (hR : 2^Fintype.card ι ≤ R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ((P^R:ℕ):ℝ) / M ≤ δ) (hn : ((P^R:ℕ):ℝ) / N ≤ δ)
    (D : Finset J) (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
    (hV : ∀ j ∈ D, (V j).Nonempty)
    (f : J → ℤ → ℝ) (hb : ∀ j ∈ D, ∀ n, |f j n| ≤ 1)
    (hC : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a) :
    let c := e396_grid_ratio ι τ M N L C
    let η := e396_grid_error ((1+δ)^e396_grid_dim ι τ * 2^R) ρ
      (((1+δ)^e396_grid_dim ι τ - 1) * 2^R) (Fintype.card ι) 1
    ∑ q, w q * |𝔼 b : τ → Fin M,
        e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) *
          e396_grid_dual L D A a V f b| ≤
      2*c*η + ((1+δ)^Fintype.card τ - 1)*2 + 2*(c-1) := by
  intro c η
  let W := e396_grid_interval ι (M+Fintype.card ι*N) N d
    (fun q => r q + (fun _ => ((Fintype.card ι*N:ℕ) : ZMod (d q))))
  let G (h : ∀ a, ι → Fin (L a + 2*C a)) (b : τ → Fin (M+Fintype.card ι*N))
      (j : J) (y : ι → τ → Fin N) := f j (e396_grid_shift_arg M L C A a V h b j y)
  have hc : 0 ≤ c := by rw [show c = _ from e396_grid_ratio_card]; positivity
  have : NeZero (M + Fintype.card ι * N) := ⟨(Nat.add_pos_left (NeZero.pos M) _).ne'⟩
  have : ∀ j, NeZero (L j + 2*C j) :=
    fun j => ⟨(Nat.add_pos_left (NeZero.pos (L j)) _).ne'⟩
  have hm' : ((P^R:ℕ):ℝ) / ((M+Fintype.card ι*N:ℕ):ℝ) ≤ δ := by
    refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_) hm
    · exact_mod_cast NeZero.pos M
    · exact_mod_cast Nat.le_add_right M (Fintype.card ι*N)
  have hr : 2^(univ : Finset ι).card ≤ R := by rwa [card_univ]
  have h₀ : ∑ q, w q * |𝔼 h, 𝔼 b, 𝔼 y, W q b y * ∏ j ∈ D, G h b j y| ≤ η := by
    have H := e396_grid_interval_cs univ_nonempty hw hs hρ
      (fun q => r q + (fun _ => ((Fintype.card ι*N:ℕ) : ZMod (d q))))
      hd hi hP hmax hr hδ hm' hn D G (fun _ _ j hj _ => hb j hj _)
      (by
        intro h b j hj
        obtain ⟨i,hi⟩ := hV j hj
        refine ⟨i, mem_univ _, fun y t => ?_⟩
        exact congrArg (f j) (e396_grid_shift_omit A a V h b hi y t))
    simpa only [card_univ] using H
  have h₁ : ∑ q, w q * |𝔼 b, 𝔼 y, W q b y| ≤ η := by
    have H := e396_grid_interval_cs (β := Unit) univ_nonempty hw hs hρ
      (fun q => r q + (fun _ => ((Fintype.card ι*N:ℕ) : ZMod (d q))))
      hd hi hP hmax hr hδ hm' hn (∅ : Finset Unit) (fun _ _ _ _ => 1)
      (by simp) (by simp)
    simpa only [prod_empty, mul_one, card_univ, Fintype.expect_const] using H
  refine e396_grid_dual_assemble hw hs hc ?_ h₀ h₁
  intro q
  have hq : (d q:ℝ) / M ≤ δ := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hm
    exact_mod_cast (hmax q).trans (Nat.le_self_pow (by
      have hp : 0 < 2 ^ Fintype.card ι := by positivity
      exact (hp.trans_le hR).ne') _)
  have hp := e396_grid_pad_bound (L := L) (M := M) r q D A a V f hb hC
  exact hp.trans (add_le_add (add_le_add le_rfl (e396_grid_base_mean hδ hq (r q))) le_rfl)

end


section

variable {ι κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [Fintype τ]
    {M N : ℕ} [NeZero M] {L C : κ → ℕ} [∀ a, NeZero (L a)]

omit [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_ratio_small {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M)
    (hh : ∀ a, ((2*C a:ℕ):ℝ) ≤ δ*L a) :
    e396_grid_ratio ι τ M N L C ≤ (1+δ)^(Fintype.card τ + Fintype.card ι * Fintype.card κ) := by
  have hm : ((M+Fintype.card ι*N:ℕ):ℝ) ≤ (1+δ)*M := by
    rw [Nat.cast_add]; linarith
  have hl : ∀ a, ((L a+2*C a:ℕ):ℝ) ≤ (1+δ)*L a := by
    intro a
    rw [Nat.cast_add]; linarith [hh a]
  have hmp : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have hlp : ∀ a, (0:ℝ) < L a := by intro a; exact_mod_cast NeZero.pos (L a)
  have hp : (0:ℝ) < (M:ℝ)^Fintype.card τ * ∏ a, (L a:ℝ)^Fintype.card ι :=
    mul_pos (pow_pos hmp _) (prod_pos (fun a _ => pow_pos (hlp a) _))
  rw [e396_grid_ratio, div_le_iff₀ hp]
  calc
    _ ≤ ((1+δ)*M)^Fintype.card τ * ∏ a, ((1+δ)*L a)^Fintype.card ι := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm _)
        (prod_le_prod₀ (fun _ _ => by positivity) (fun a _ => pow_le_pow_left₀
          (by positivity) (hl a) _)) (by positivity) (by positivity)
    _ = _ := by
      simp only [mul_pow, prod_mul_distrib, prod_const, card_univ, pow_add, pow_mul]
      ring

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_error_nonneg {B ρ ε : ℝ} (hε : 0 ≤ ε) (k a : ℕ) :
    0 ≤ e396_grid_error B ρ ε k a := by
  cases k with
  | zero => exact hε
  | succ k => exact Real.sqrt_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_tolerance (k r m t u : ℕ) (δ : ℝ) : ℝ :=
  2 * (1+δ)^(t + k*u) *
      e396_grid_error ((1+δ)^m * 2^r) δ (((1+δ)^m - 1)*2^r) k 1 +
    ((1+δ)^t - 1)*2 + 2*((1+δ)^(t+k*u)-1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_tolerance_small (k r m t u : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, e396_grid_tolerance k r m t u δ < ε := by
  have h₀ := e396_grid_error_joint k 1
    (B := fun δ : ℝ => (1+δ)^m * 2^r) (ρ := fun δ => δ)
    (ε := fun δ => ((1+δ)^m - 1) * 2^r) (by fun_prop) continuous_id (by fun_prop)
  have h : Continuous (e396_grid_tolerance k r m t u) := by
    unfold e396_grid_tolerance
    fun_prop
  have hz : e396_grid_tolerance k r m t u 0 = 0 := by
    simp [e396_grid_tolerance, e396_grid_error_zero]
  have ht := h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), e396_grid_tolerance k r m t u δ < ε :=
    ht.eventually (gt_mem_nhds (hz.trans_lt hε))
  exact (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.and hev).exists

section

variable (ι κ τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

                                                                          
                                                                            
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dual_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q J : Type} [Fintype Q] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {M N P : ℕ} [NeZero M] [NeZero N] {L C : κ → ℕ} [∀ a, NeZero (L a)]
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1) (_ : ∀ q, w q ≤ δ)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / M ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / N ≤ δ)
      (_ : ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M) (_ : ∀ a, ((2*C a:ℕ):ℝ) ≤ δ*L a)
      (D : Finset J) (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
      (_ : ∀ j ∈ D, (V j).Nonempty) (f : J → ℤ → ℝ) (_ : ∀ j ∈ D, ∀ n, |f j n| ≤ 1)
      (_ : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a),
    ∑ q, w q * |𝔼 b : τ → Fin M,
        e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) *
          e396_grid_dual L D A a V f b| < ε := by
  let k := Fintype.card ι
  obtain ⟨δ,hδ,ht⟩ := e396_grid_tolerance_small k (2^k)
    (e396_grid_dim ι τ) (Fintype.card τ) (Fintype.card κ) hε
  refine ⟨δ,hδ,?_⟩
  intro Q J _ d _ M N P _ _ L C _ w hw hs hρ r hd hi hP hmax hm hn hpad haux
    D A a V hV f hb hC
  refine lt_of_le_of_lt (e396_grid_dual_bound (L := L) hw hs hρ r hd hi hP hmax
    le_rfl hδ.le hm hn D A a V hV f hb hC) ?_
  refine lt_of_le_of_lt ?_ ht
  have hc := e396_grid_ratio_small (τ := τ) hδ.le hpad haux
  have hnn : 0 ≤ ((1+δ)^e396_grid_dim ι τ - 1) * 2^(2^k) :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)
  have hη := e396_grid_error_nonneg (B := (1+δ)^e396_grid_dim ι τ * 2^(2^k))
    (ρ := δ) hnn k 1
  unfold e396_grid_tolerance
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) hη) le_rfl)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hc _) (by norm_num))

end
end

                
section
open Finset Function
open scoped BigOperators Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_fiber (h : X → Y) (r : Y) : Finset X :=
  univ.filter (fun x => h x = r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_centered_fiber (h : X → Y) (r : Y) (f : X → ℝ) :
    (𝔼 x, e396_grid_weight r (h x) * f x) =
      (𝔼 x, e396_grid_weight r (h x)) * (𝔼 x ∈ e396_grid_fiber h r, f x) +
        ((𝔼 x ∈ e396_grid_fiber h r, f x) - 𝔼 x, f x) := by
  let W (x : X) := e396_grid_weight r (h x)
  let s := e396_grid_fiber h r
  have he : (𝔼 x, (W x + 1) * f x) = (𝔼 x, (W x + 1)) * (𝔼 x ∈ s, f x) := by
    have h₀ : (∑ x, (W x + 1) * f x) = Fintype.card Y * ∑ x ∈ s, f x := by
      simp only [W, e396_grid_weight, sub_add_cancel, ite_mul, zero_mul,
        ← Finset.sum_filter, ← Finset.mul_sum, s, e396_grid_fiber]
    have h₁ : (∑ x, (W x + 1)) = (Fintype.card Y:ℝ) * s.card := by
      simp only [W, e396_grid_weight, sub_add_cancel, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, s, e396_grid_fiber]
      ring
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, h₀, h₁,
      div_mul_eq_mul_div, mul_assoc (Fintype.card Y:ℝ), Finset.card_mul_expect]
  simp only [add_mul, one_mul, Finset.expect_add_distrib, Fintype.expect_const] at he
  change (𝔼 x, W x * f x) = (𝔼 x, W x) * (𝔼 x ∈ s, f x) + ((𝔼 x ∈ s, f x) - 𝔼 x, f x)
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_normalize (h : X → Y) (r : Y) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) :
    |(𝔼 x ∈ e396_grid_fiber h r, f x) - 𝔼 x, f x| ≤
      |𝔼 x, e396_grid_weight r (h x) * f x| + |𝔼 x, e396_grid_weight r (h x)| := by
  have hb : |𝔼 x ∈ e396_grid_fiber h r, f x| ≤ 1 := by
    rcases (e396_grid_fiber h r).eq_empty_or_nonempty with h₀ | h₀
    · simp [h₀]
    · exact (abs_expect_le _ _).trans (Finset.expect_le h₀ (fun x _ => hf x))
  rw [← sub_eq_iff_eq_add'.mpr (e396_grid_centered_fiber h r f)]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hb

end

section

variable {ι κ τ J : Type} {L : κ → ℕ} {M : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [∀ a, NeZero (L a)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dual_one (D : Finset J) (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ)
    (V : J → Finset ι) (b : τ → Fin M) :
    e396_grid_dual L D A a V (fun _ _ => 1) b = 1 := by
  simp [e396_grid_dual]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dual_abs (D : Finset J) (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ)
    (V : J → Finset ι) {f : J → ℤ → ℝ} (hb : ∀ j ∈ D, ∀ n, |f j n| ≤ 1)
    (b : τ → Fin M) :
    |e396_grid_dual L D A a V f b| ≤ 1 := by
  unfold e396_grid_dual
  refine (abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro h _
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j hj => hb j hj _)

end

section

variable (ι κ τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

                                                                               
                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_dual_sample {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q J : Type} [Fintype Q] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {M N P : ℕ} [NeZero M] [NeZero N] {L C : κ → ℕ} [∀ a, NeZero (L a)]
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1) (_ : ∀ q, w q ≤ δ)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / M ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / N ≤ δ)
      (_ : ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M) (_ : ∀ a, ((2*C a:ℕ):ℝ) ≤ δ*L a)
      (D : Finset J) (A : κ → (τ → ℤ) →+ ℤ) (a : J → κ) (V : J → Finset ι)
      (_ : ∀ j ∈ D, (V j).Nonempty) (f : J → ℤ → ℝ) (_ : ∀ j ∈ D, ∀ n, |f j n| ≤ 1)
      (_ : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a),
    let F (b : τ → Fin M) := e396_grid_dual L D A a V f b
    ∑ q, w q * |(𝔼 b ∈ e396_grid_fiber
      (fun z : τ → Fin M => fun t => ((z t).val : ZMod (d q))) (r q), F b) - 𝔼 b, F b| < ε := by
  obtain ⟨δ, hδ, H⟩ := e396_grid_dual_uniform ι κ τ (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro Q J _ d _ M N P _ _ L C _ w hw hs hρ r hd hi hP hmax hm hn hpad haux
    D A a V hV f hb hC F
  have H₁ := H w hw hs hρ r hd hi hP hmax hm hn hpad haux D A a V hV f hb hC
  have H₂ := H w hw hs hρ r hd hi hP hmax hm hn hpad haux D A a V hV
    (fun _ _ => 1) (by simp) hC
  simp only [e396_grid_dual_one, mul_one] at H₂
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left
    (e396_grid_normalize (fun z : τ → Fin M => fun t => ((z t).val : ZMod (d q))) (r q)
      (e396_grid_dual_abs (L := L) D A a V hb)) (hw q))) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact (add_lt_add H₁ H₂).trans_eq (add_halves ε)

end
end

               
section
open Finset Function
open scoped BigOperators Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_compare {e : X → Y} (he : Injective e) {F : X → ℝ} {G : Y → ℝ}
    (h : ∀ x, G (e x) = F x) {B : ℝ} (hb : ∀ y, |G y| ≤ B)
    {c : ℝ} (hc : c = (Fintype.card Y : ℝ) / Fintype.card X) :
    |𝔼 x, F x| ≤ c * |𝔼 y, G y| + (c-1) * B := by
  have hc' : 0 ≤ c := by rw [hc]; positivity
  have hp := e396_grid_transfer_nonneg (e := fun _ : Unit => e) (fun _ => he)
    (f := fun x => B + F x) (g := fun _ y => B + G y)
    (fun _ y => by linarith [(abs_le.mp (hb y)).1]) (fun _ x => by rw [h])
  have hm := e396_grid_transfer_nonneg (e := fun _ : Unit => e) (fun _ => he)
    (f := fun x => B - F x) (g := fun _ y => B - G y)
    (fun _ y => by linarith [(abs_le.mp (hb y)).2]) (fun _ x => by rw [h])
  simp only [← hc, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const] at hp hm
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (𝔼 y, G y)) hc'
  have hg := mul_le_mul_of_nonneg_left (neg_le_abs (𝔼 y, G y)) hc'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

section

variable {τ : Type} {H M D : ℕ} [NeZero D]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_split (h : H ≤ D*M) (b : τ → Fin H) :
    (τ → Fin D) × (τ → Fin M) :=
  (fun t => ⟨(b t).val % D, Nat.mod_lt _ (NeZero.pos D)⟩,
   fun t => ⟨(b t).val / D, (Nat.div_lt_iff_lt_mul (NeZero.pos D)).mpr
      ((b t).isLt.trans_le (h.trans_eq (Nat.mul_comm D M)))⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_join (u : τ → Fin D) (b : τ → Fin M) : τ → ℤ :=
  fun t => (u t).val + D * ((b t).val : ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_join_split (h : H ≤ D*M) (b : τ → Fin H) :
    e396_grid_join (e396_grid_split h b).1 (e396_grid_split h b).2 = e396_grid_vec b := by
  funext t
  change (((b t).val % D : ℕ):ℤ) + (D:ℤ) * (((b t).val / D : ℕ):ℤ) = (b t).val
  exact_mod_cast Nat.mod_add_div (b t).val D

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_split_inj (h : H ≤ D*M) :
    Injective (e396_grid_split (τ := τ) h) := by
  intro b c he
  apply e396_grid_vec_inj
  rw [← e396_grid_join_split h b, ← e396_grid_join_split h c, he]

omit [NeZero D] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_join_residue {d : ℕ} (hc : D.Coprime d)
    (r : τ → ZMod d) (u : τ → Fin D) :
    ∃ r' : τ → ZMod d, ∀ b : τ → Fin M,
      (fun t => (e396_grid_join u b t : ZMod d)) = r ↔
      (fun t => ((b t).val : ZMod d)) = r' := by
  let z := ZMod.unitOfCoprime D hc
  refine ⟨fun t => (↑z⁻¹ : ZMod d) * (r t - (u t).val), ?_⟩
  intro b
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro t
  rw [e396_grid_join, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast]
  change ((u t).val : ZMod d) + (z : ZMod d) * (b t).val = r t ↔ _
  rw [← eq_sub_iff_add_eq']
  constructor
  · intro h
    rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul]

variable [Fintype τ] [DecidableEq τ]

omit [NeZero D] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_join_weight {d : ℕ} [NeZero d] (hc : D.Coprime d)
    (r : τ → ZMod d) (u : τ → Fin D) :
    ∃ r' : τ → ZMod d, ∀ b : τ → Fin M,
      e396_grid_weight r (fun t => (e396_grid_join u b t : ZMod d)) =
      e396_grid_weight r' (fun t => ((b t).val : ZMod d)) := by
  obtain ⟨r', h⟩ := e396_grid_join_residue (M := M) hc r u
  refine ⟨r', fun b => ?_⟩
  by_cases he : (fun t => ((b t).val : ZMod d)) = r'
  · simp only [e396_grid_weight, ite_eq_left he, ite_eq_left ((h b).mpr he)]
  · simp only [e396_grid_weight, ite_eq_right he, ite_eq_right (mt (h b).mp he)]

omit [NeZero D] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_weight_bound {d P : ℕ} [NeZero d] (hd : d ≤ P) (r y : τ → ZMod d) :
    |e396_grid_weight r y| ≤ (P:ℝ)^Fintype.card τ + 1 := by
  have h : (Fintype.card (τ → ZMod d) : ℝ) ≤ (P:ℝ)^Fintype.card τ := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  unfold e396_grid_weight
  refine (abs_sub _ _).trans (add_le_add ?_ (by simp))
  split
  · rw [abs_of_nonneg (by positivity)]
    exact h
  · rw [abs_zero]
    positivity

end

section

variable {τ Q : Type} [Fintype τ] [DecidableEq τ] [Fintype Q]
    {D H M P : ℕ} [NeZero D] [NeZero H] [NeZero M] {d : Q → ℕ} [∀ q, NeZero (d q)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_pad_ratio (τ : Type) [Fintype τ] (D M H : ℕ) : ℝ :=
  ((D:ℝ)*M/H)^Fintype.card τ

omit [NeZero D] [NeZero H] [NeZero M] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pad_ratio_eq :
    e396_grid_pad_ratio τ D M H =
      (Fintype.card ((τ → Fin D) × (τ → Fin M)) : ℝ) / Fintype.card (τ → Fin H) := by
  simp only [e396_grid_pad_ratio, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, div_pow, mul_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_slice (hH : H ≤ D*M)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    (r : ∀ q, τ → ZMod (d q)) (hc : ∀ q, D.Coprime (d q))
    (hmax : ∀ q, d q ≤ P)
    (F : (τ → ℤ) → ℝ) (hb : ∀ z, |F z| ≤ 1) (U : (τ → Fin D) → ℝ)
    (hU : ∀ u, ∀ r' : ∀ q, τ → ZMod (d q),
      ∑ q, w q * |𝔼 b : τ → Fin M,
        e396_grid_weight (r' q) (fun t => ((b t).val : ZMod (d q))) *
          F (e396_grid_join u b)| ≤ U u) :
    let c := e396_grid_pad_ratio τ D M H
    ∑ q, w q * |𝔼 b : τ → Fin H,
        e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) *
          F (e396_grid_vec b)| ≤
      c * (𝔼 u, U u) + (c-1) * ((P:ℝ)^Fintype.card τ+1) := by
  intro c
  let G (q : Q) (z : (τ → Fin D) × (τ → Fin M)) :=
    e396_grid_weight (r q) (fun t => (e396_grid_join z.1 z.2 t : ZMod (d q))) *
      F (e396_grid_join z.1 z.2)
  have hc' : 0 ≤ c := by unfold c e396_grid_pad_ratio; positivity
  have Hq (q : Q) : |𝔼 b : τ → Fin H,
        e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) *
          F (e396_grid_vec b)| ≤
      c * |𝔼 z, G q z| + (c-1) * ((P:ℝ)^Fintype.card τ+1) := by
    refine e396_grid_compare (e396_grid_split_inj hH) ?_ ?_ e396_grid_pad_ratio_eq
    · intro b
      simp only [G, e396_grid_join_split, e396_grid_vec, Int.cast_natCast]
    · intro z
      unfold G
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans
        (e396_grid_weight_bound (hmax q) _ _)
  have Hu (u : τ → Fin D) : ∑ q, w q * |𝔼 b, G q (u,b)| ≤ U u := by
    choose r' hr using fun q => e396_grid_join_weight (M := M) (hc q) (r q) u
    simpa only [G, hr] using hU u r'
  have HG : ∑ q, w q * |𝔼 z, G q z| ≤ 𝔼 u, U u := by
    refine le_trans ?_ (expect_le_expect (fun u _ => Hu u))
    rw [expect_sum_comm]
    refine sum_le_sum fun q _ => ?_
    rw [← univ_product_univ, Finset.expect_product, ← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (abs_expect_le _ _) (hw q)
  refine (sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (Hq q) (hw q))).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul,
    mul_left_comm (w _) c, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left HG hc') le_rfl

end
end

                 
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_finIco (H : ℕ) : Fin H ≃ Ico (0:ℤ) H where
  toFun x := ⟨x.val,mem_Ico.mpr ⟨by positivity,by exact_mod_cast x.isLt⟩⟩
  invFun x := ⟨x.val.toNat,by have := mem_Ico.mp x.property; omega⟩
  left_inv x := Fin.ext (by simp)
  right_inv x := Subtype.ext (Int.toNat_of_nonneg (mem_Ico.mp x.property).1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_test_fin (s : Finset ι) (L : ℕ) (g : Finset ι → ℤ → ℝ) (x : ℤ) :
    e396_interval_dual s L g x = 𝔼 y : ι → Fin L, ∏ T ∈ s.powerset.erase ∅,
        g T (x + ∑ i ∈ T, ((y i).val:ℤ)) := by
  symm
  exact Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl ι) (e396_grid_finIco L))
    _ _ (fun _ => rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_product_eq {M : ℕ} (s : κ → Finset ι) (L : κ → ℕ)
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    (f : κ → Finset ι → ℤ → ℝ) (b : τ → Fin M) :
    (∏ j, e396_interval_dual (s j) (L j) (f j) (c j + A j (e396_grid_vec b))) =
      e396_grid_dual L (univ.sigma fun j => (s j).powerset.erase ∅)
        A Sigma.fst Sigma.snd (fun j x => f j.1 j.2 (c j.1 + x)) b := by
  unfold e396_grid_dual
  simp only [e396_grid_test_fin, prod_sigma, e396_grid_dual_arg, add_assoc]
  symm
  exact e396_grid_pi_expect (X := fun j => ι → Fin (L j))
    (fun j y => ∏ T ∈ (s j).powerset.erase ∅,
      f j T (c j + (A j (e396_grid_vec b) + ∑ i ∈ T, ((y i).val : ℤ))))

end

section

variable (ι κ τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

                                                                                   
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_product_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q : Type} [Fintype Q] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {M N P : ℕ} [NeZero M] [NeZero N] {L C : κ → ℕ} [∀ a, NeZero (L a)]
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1) (_ : ∀ q, w q ≤ δ)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / M ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / N ≤ δ)
      (_ : ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M) (_ : ∀ a, ((2*C a:ℕ):ℝ) ≤ δ*L a)
      (s : κ → Finset ι) (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
      (f : κ → Finset ι → ℤ → ℝ)
      (_ : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ n, |f j T n| ≤ 1)
      (_ : ∀ a z, |A a (e396_grid_vec (N := N) z)| ≤ C a),
    ∑ q, w q * |𝔼 b : τ → Fin M,
        e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) *
          ∏ j, e396_interval_dual (s j) (L j) (f j) (c j + A j (e396_grid_vec b))| < ε := by
  obtain ⟨δ,hδ,H⟩ := e396_grid_dual_uniform ι κ τ hε
  refine ⟨δ,hδ,?_⟩
  intro Q _ d _ M N P _ _ L C _ w hw hs hρ r hd hi hP hmax hm hn hpad haux s A c f hb hC
  simp only [e396_grid_product_eq]
  refine H w hw hs hρ r hd hi hP hmax hm hn hpad haux _ A _ _ ?_ _ ?_ hC
  · intro j hj
    exact nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_sigma.mp hj).2).1
  · intro j hj n
    exact hb j.1 j.2 (mem_sigma.mp hj).2 _

end
end

              
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι κ τ : Type} {D M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_mask (m : κ → ℕ) (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    (x : τ → ℤ) : ℝ :=
  if ∀ j, (m j : ℤ) ∣ c j + A j x then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mask_bounds (m : κ → ℕ) (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    (x : τ → ℤ) :
    0 ≤ e396_grid_mask m A c x ∧ e396_grid_mask m A c x ≤ 1 := by
  unfold e396_grid_mask
  split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_join_form (u : τ → Fin D) (b : τ → Fin M) (A : (τ → ℤ) →+ ℤ) :
    A (e396_grid_join u b) = A (e396_grid_vec u) + (D:ℤ)*A (e396_grid_vec b) := by
  rw [show e396_grid_join u b = e396_grid_vec u + (D:ℤ) • e396_grid_vec b by
    funext t; simp [e396_grid_join, e396_grid_vec], map_add, map_zsmul, smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mask_join {m : κ → ℕ} (hm : ∀ j, m j ∣ D)
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ) (u : τ → Fin D) (b : τ → Fin M) :
    e396_grid_mask m A c (e396_grid_join u b) = e396_grid_mask m A c (e396_grid_vec u) := by
  have he (j : κ) : ((m j:ℤ) ∣ c j + A j (e396_grid_join u b)) ↔
      ((m j:ℤ) ∣ c j + A j (e396_grid_vec u)) := by
    rw [e396_grid_join_form, ← add_assoc]
    exact dvd_add_left (dvd_mul_of_dvd_left (by exact_mod_cast hm j) _)
  simp only [e396_grid_mask, he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_scale_form (D m : ℕ) (A : (τ → ℤ) →+ ℤ) : (τ → ℤ) →+ ℤ :=
  ((D/m:ℕ):ℤ) • A

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_div_join {m : ℕ} (hm : m ∣ D) (hp : 0 < m)
    (A : (τ → ℤ) →+ ℤ) (c : ℤ) (u : τ → Fin D) (b : τ → Fin M) :
    (c + A (e396_grid_join u b)) / m =
      (c + A (e396_grid_vec u)) / m +
        e396_grid_scale_form D m A (e396_grid_vec b) := by
  have hD : (D:ℤ) = m * ((D/m:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hm).symm
  have ha : e396_grid_scale_form D m A (e396_grid_vec b) =
      ((D/m:ℕ):ℤ) * A (e396_grid_vec b) := by
    simp [e396_grid_scale_form]
  rw [e396_grid_join_form, ← add_assoc, ha, hD, mul_assoc, Int.add_mul_ediv_left _ _
    (by exact_mod_cast hp.ne')]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_divisor (m L : κ → ℕ) (s : κ → Finset ι)
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    (f : κ → Finset ι → ℤ → ℝ) (x : τ → ℤ) : ℝ :=
  e396_grid_mask m A c x * ∏ j,
    e396_interval_dual (s j) (L j) (f j) ((c j + A j x) / m j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_divisor_abs {m L : κ → ℕ} [∀ j, NeZero (L j)] {s : κ → Finset ι}
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    {f : κ → Finset ι → ℤ → ℝ}
    (hb : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ n, |f j T n| ≤ 1)
    (x : τ → ℤ) : |e396_grid_divisor m L s A c f x| ≤ e396_grid_mask m A c x := by
  unfold e396_grid_divisor
  rw [abs_mul, abs_of_nonneg (e396_grid_mask_bounds m A c x).1, abs_prod]
  exact mul_le_of_le_one_right (e396_grid_mask_bounds m A c x).1
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ =>
      e396_interval_dual_bound (s j) (L j) (NeZero.pos _) (f j) (hb j) _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_divisor_join {m L : κ → ℕ} (hm : ∀ j, m j ∣ D) (hp : ∀ j, 0 < m j)
    (s : κ → Finset ι) (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    (f : κ → Finset ι → ℤ → ℝ) (u : τ → Fin D) (b : τ → Fin M) :
    e396_grid_divisor m L s A c f (e396_grid_join u b) =
      e396_grid_mask m A c (e396_grid_vec u) * ∏ j,
        e396_interval_dual (s j) (L j) (f j)
          ((c j + A j (e396_grid_vec u)) / m j +
            e396_grid_scale_form D (m j) (A j) (e396_grid_vec b)) := by
  unfold e396_grid_divisor
  rw [e396_grid_mask_join hm]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [e396_grid_div_join (hm j) (hp j)]

end

section

variable (ι κ τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

                                                                        
                                                                   
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_divisor_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q : Type} [Fintype Q] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {D H M N P : ℕ} [NeZero D] [NeZero H] [NeZero M] [NeZero N]
      {L C m : κ → ℕ} [∀ j, NeZero (L j)] (_ : H ≤ D*M)
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1) (_ : ∀ q, w q ≤ δ)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P) (_ : ∀ q, D.Coprime (d q))
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / M ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / N ≤ δ)
      (_ : ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M) (_ : ∀ j, ((2*C j:ℕ):ℝ) ≤ δ*L j)
      (_ : ∀ j, m j ∣ D) (_ : ∀ j, 0 < m j)
      (s : κ → Finset ι) (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
      (f : κ → Finset ι → ℤ → ℝ)
      (_ : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ n, |f j T n| ≤ 1)
      (_ : ∀ j z, |e396_grid_scale_form D (m j) (A j) (e396_grid_vec (N := N) z)| ≤ C j),
    let R := e396_grid_pad_ratio τ D M H
    ∑ q, w q * |𝔼 b : τ → Fin H,
        e396_grid_weight (r q) (fun t => ((b t).val : ZMod (d q))) *
          e396_grid_divisor m L s A c f (e396_grid_vec b)| ≤
      R * (𝔼 u : τ → Fin D, e396_grid_mask m A c (e396_grid_vec u) * ε) +
        (R-1) * ((P:ℝ)^Fintype.card τ+1) := by
  obtain ⟨δ,hδ,T⟩ := e396_grid_product_uniform ι κ τ hε
  refine ⟨δ,hδ,?_⟩
  intro Q _ d _ D H M N P _ _ _ _ L C m _ hH w hw hs hρ r hd hi hP hmax hc
    hM hN hpad haux hm hp s A c f hb hC R
  refine e396_grid_slice hH hw hs r hc hmax _ (fun x =>
    (e396_grid_divisor_abs (L := L) A c hb x).trans (e396_grid_mask_bounds m A c x).2)
    (fun u => e396_grid_mask m A c (e396_grid_vec u) * ε) ?_
  intro u r'
  have hu := T w hw hs hρ r' hd hi hP hmax hM hN hpad haux s
    (fun j => e396_grid_scale_form D (m j) (A j))
    (fun j => (c j + A j (e396_grid_vec u)) / m j) f hb hC
  have hn := (e396_grid_mask_bounds m A c (e396_grid_vec u)).1
  simp only [e396_grid_divisor_join hm hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu.le hn)
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mul_left_comm (e396_grid_mask _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (hw q)
  conv_lhs =>
    enter [1,2,b]
    rw [mul_left_comm]
  rw [← Finset.mul_expect, abs_mul, abs_of_nonneg hn]

end
end

                
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype τ] [DecidableEq τ] {D H M : ℕ} [NeZero D] [NeZero H] [NeZero M]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_mask_mass (D M H : ℕ) (m : κ → ℕ)
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ) : ℝ :=
  e396_grid_pad_ratio τ D M H * 𝔼 u : τ → Fin D, e396_grid_mask m A c (e396_grid_vec u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_divisor_mean (hH : H ≤ D*M)
    {m L : κ → ℕ} [∀ j, NeZero (L j)] (hm : ∀ j, m j ∣ D) {s : κ → Finset ι}
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
    {f : κ → Finset ι → ℤ → ℝ}
    (hb : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ n, |f j T n| ≤ 1) :
    |𝔼 b : τ → Fin H, e396_grid_divisor m L s A c f (e396_grid_vec b)| ≤
      e396_grid_mask_mass D M H m A c := by
  let G (z : (τ → Fin D) × (τ → Fin M)) : ℝ :=
    e396_grid_mask m A c (e396_grid_join z.1 z.2)
  have he := e396_grid_transfer_nonneg
    (e := fun _ : Unit => e396_grid_split (τ := τ) hH)
    (fun _ => e396_grid_split_inj hH)
    (f := fun b => e396_grid_mask m A c (e396_grid_vec b))
    (g := fun _ z => G z) (fun _ _ => (e396_grid_mask_bounds _ _ _ _).1)
    (fun _ b => by simp only [G, e396_grid_join_split])
  simp only [← univ_product_univ, Finset.expect_product, G, e396_grid_mask_join hm,
    Fintype.expect_const, ← e396_grid_pad_ratio_eq] at he
  exact (abs_expect_le _ _).trans ((expect_le_expect fun b _ =>
    e396_grid_divisor_abs A c hb _).trans he)

end

section

variable {Q : Type} [Fintype Q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_keep (w : Q → ℝ) (U : Set Q) : ℝ :=
  ∑ q : U, w q.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_keep_sum (w : Q → ℝ) (U : Set Q) {T : Q → ℝ} :
    (∑ q, w q * (if q ∈ U then T q else 0)) = ∑ q : U, w q.1 * T q.1 := by
  simp only [mul_ite, mul_zero, ← sum_filter]
  exact Finset.sum_subtype _ (fun q => by simp) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_keep_bounds {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    (U : Set Q) : e396_grid_keep w U ≤ 1 := by
  have he := e396_grid_keep_sum w U (T := fun _ => 1)
  simp only [mul_one] at he
  refine le_trans (le_of_eq he.symm) (le_trans ?_ hs.le)
  exact sum_le_sum fun q _ => mul_le_of_le_one_right (hw q) (by split <;> norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_keep_deleted {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    (U : Set Q) (hU : 0 < e396_grid_keep w U) {T : Q → ℝ} {a B E : ℝ}
    (ha : |a| ≤ B) (h : ∑ q : U, w q.1 / e396_grid_keep w U * |T q.1 - a| ≤ E) :
    ∑ q, w q * |(if q ∈ U then T q else 0) - a| ≤
      E + (1 - e396_grid_keep w U) * B := by
  have hk := e396_grid_keep_bounds hw hs U
  have he : (∑ q : U, w q.1 * |T q.1 - a|) / e396_grid_keep w U ≤ E := by
    simpa only [sum_div, div_mul_eq_mul_div] using h
  have hb : ∑ q : U, w q.1 * |T q.1 - a| ≤ E := by
    have hn : 0 ≤ E := le_trans (div_nonneg (sum_nonneg fun q _ =>
      mul_nonneg (hw _) (abs_nonneg _)) hU.le) he
    exact ((div_le_iff₀ hU).mp he).trans (mul_le_of_le_one_right hn hk)
  calc
    _ = (∑ q, w q * (if q ∈ U then |T q - a| else 0)) +
          (∑ q, w q * |a|) - ∑ q, w q * (if q ∈ U then |a| else 0) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ => by by_cases hq : q ∈ U <;> simp [hq]
    _ = (∑ q : U, w q.1 * |T q.1 - a|) + (1 - e396_grid_keep w U) * |a| := by
      rw [e396_grid_keep_sum, e396_grid_keep_sum, ← sum_mul, ← sum_mul, hs,
        e396_grid_keep]
      ring
    _ ≤ _ := add_le_add hb (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hk))

end

section

variable (ι κ τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_sampled {q : ℕ} [NeZero q] (H : ℕ)
    (r : τ → ZMod q) (F : (τ → ℤ) → ℝ) : ℝ :=
  𝔼 b : τ → Fin H,
    (e396_grid_weight r (fun t => ((b t).val : ZMod q)) + 1) * F (e396_grid_vec b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_sampled_sub {q : ℕ} [NeZero q] (H : ℕ)
    (r : τ → ZMod q) (F : (τ → ℤ) → ℝ) :
    e396_grid_sampled τ H r F - (𝔼 b : τ → Fin H, F (e396_grid_vec b)) =
      𝔼 b : τ → Fin H, e396_grid_weight r (fun t => ((b t).val : ZMod q)) *
        F (e396_grid_vec b) := by
  simp only [e396_grid_sampled, add_mul, one_mul, expect_add_distrib, add_sub_cancel_right]

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_deleted_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q : Type} [Fintype Q] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {D H M N P : ℕ} [NeZero D] [NeZero H] [NeZero M] [NeZero N]
      {L C m : κ → ℕ} [∀ j, NeZero (L j)] (_ : H ≤ D*M)
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P) (U : Set Q)
      (_ : ∀ q ∈ U, D.Coprime (d q)) (_ : 0 < e396_grid_keep w U)
      (_ : ∀ q ∈ U, w q / e396_grid_keep w U ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / M ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / N ≤ δ)
      (_ : ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M) (_ : ∀ j, ((2*C j:ℕ):ℝ) ≤ δ*L j)
      (_ : ∀ j, m j ∣ D) (_ : ∀ j, 0 < m j)
      (s : κ → Finset ι) (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ)
      (f : κ → Finset ι → ℤ → ℝ)
      (_ : ∀ j, ∀ T ∈ (s j).powerset.erase ∅, ∀ n, |f j T n| ≤ 1)
      (_ : ∀ j z, |e396_grid_scale_form D (m j) (A j) (e396_grid_vec (N := N) z)| ≤ C j),
    let F := e396_grid_divisor m L s A c f
    let R := e396_grid_pad_ratio τ D M H
    ∑ q, w q * |(if q ∈ U then e396_grid_sampled τ H (r q) F else 0) -
        𝔼 b : τ → Fin H, F (e396_grid_vec b)| ≤
      e396_grid_mask_mass D M H m A c * (ε + (1 - e396_grid_keep w U)) +
        (R-1) * ((P:ℝ)^Fintype.card τ+1) := by
  obtain ⟨δ,hδ,T⟩ := e396_grid_divisor_uniform ι κ τ hε
  refine ⟨δ,hδ,?_⟩
  intro Q _ d _ D H M N P _ _ _ _ L C m _ hH w hw hs r hd hi hP hmax U hc hU hρ
    hM hN hpad haux hm hp s A c f hb hC F R
  let w' (q : U) := w q.1 / e396_grid_keep w U
  have hw' (q : U) : 0 ≤ w' q := div_nonneg (hw _) hU.le
  have hs' : ∑ q, w' q = 1 := by
    unfold w'
    rw [← sum_div]
    exact div_self hU.ne'
  have hu := T (d := fun q : U => d q.1) hH w' hw' hs' (fun q => hρ _ q.2)
    (fun q => r q.1) (fun q => hd _) (hi.comp Subtype.val_injective) hP
    (fun q => hmax _) (fun q => hc _ q.2) hM hN hpad haux hm hp s A c f hb hC
  refine le_trans (e396_grid_keep_deleted hw hs U hU
    (e396_grid_divisor_mean (L := L) hH hm A c hb)
    (E := R * (𝔼 u : τ → Fin D, e396_grid_mask m A c (e396_grid_vec u) * ε) +
        (R-1) * ((P:ℝ)^Fintype.card τ+1)) ?_) ?_
  · simp only [e396_grid_sampled_sub]
    exact hu
  · rw [← Finset.expect_mul]
    unfold e396_grid_mask_mass R
    exact le_of_eq (by ring)

end
end

               
section
open Finset
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_cube (ι : Type) [Fintype ι] [DecidableEq ι] (g : ℤ → ℝ)
    (n : ℤ) (b : Option (ι ⊕ ι) → ℤ) : ℝ :=
  ∏ T : Finset ι, g (n + b none + ∑ i, if i ∈ T then b (some (.inr i)) else b (some (.inl i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_residue (ι : Type) (q : ℕ) (n : ℤ) : Option (ι ⊕ ι) → ZMod q :=
  fun c => c.elim (-(n:ZMod q)) (fun _=>0)
end
end

               
section
open Finset Function
open scoped BigOperators Classical

section

variable {τ Q J : Type} [Fintype τ] [DecidableEq τ] [Fintype Q] [Fintype J]
    {d : Q → ℕ} [∀ q, NeZero (d q)]

omit [Fintype Q] [∀ q, NeZero (d q)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_sampled_sum {p : ℕ} [NeZero p] (H : ℕ)
    (r : τ → ZMod p) (coeff : J → ℝ) (F : J → (τ → ℤ) → ℝ) :
    e396_grid_sampled τ H r (fun x => ∑ j, coeff j * F j x) =
      ∑ j, coeff j * e396_grid_sampled τ H r (F j) := by
  simp only [e396_grid_sampled, Finset.mul_sum, Finset.mul_expect]
  rw [expect_sum_comm]
  exact sum_congr rfl fun j _ => expect_congr rfl fun b _ => by ring

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mixed_bound (H : ℕ)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (r : ∀ q, τ → ZMod (d q))
    (coeff : J → ℝ) (U : J → Set Q) (F : J → (τ → ℤ) → ℝ)
    {E : J → ℝ}
    (h : ∀ j, ∑ q, w q * |(if q ∈ U j then e396_grid_sampled τ H (r q) (F j) else 0) -
        𝔼 b : τ → Fin H, F j (e396_grid_vec b)| ≤ E j) :
    ∑ q, w q *
      |e396_grid_sampled τ H (r q) (fun x => ∑ j, (if q ∈ U j then coeff j else 0) * F j x) -
        𝔼 b : τ → Fin H, ∑ j, coeff j * F j (e396_grid_vec b)| ≤
      ∑ j, |coeff j| * E j := by
  let T (q : Q) (j : J) :=
    (if q ∈ U j then e396_grid_sampled τ H (r q) (F j) else 0) -
       𝔼 b : τ → Fin H, F j (e396_grid_vec b)
  calc
    _ ≤ ∑ q, w q * ∑ j, |coeff j * T q j| := by
      refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (hw q)
      refine le_trans (le_of_eq ?_) (abs_sum_le_sum_abs _ _)
      rw [e396_grid_sampled_sum, expect_sum_comm, ← sum_sub_distrib]
      refine congrArg abs (sum_congr rfl fun j _ => ?_)
      rw [← Finset.mul_expect]
      unfold T
      by_cases hj : q ∈ U j <;> simp [hj, mul_sub]
    _ = ∑ j, |coeff j| * ∑ q, w q * |T q j| := by
      simp only [Finset.mul_sum, abs_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun q _ => by ring
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

end

section

variable (ι κ τ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

                                                                      
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mixed_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q J : Type} [Fintype Q] [Fintype J] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {D M : J → ℕ} {H N P : ℕ} [∀ j, NeZero (D j)] [NeZero H] [∀ j, NeZero (M j)] [NeZero N]
      {L C m : J → κ → ℕ} [∀ j k, NeZero (L j k)] (_ : ∀ j, H ≤ D j*M j)
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P) (U : J → Set Q)
      (_ : ∀ j, ∀ q ∈ U j, (D j).Coprime (d q)) (_ : ∀ j, 0 < e396_grid_keep w (U j))
      (_ : ∀ j, ∀ q ∈ U j, w q / e396_grid_keep w (U j) ≤ δ)
      (_ : ∀ j, ((P^(2^Fintype.card ι):ℕ):ℝ) / M j ≤ δ)
      (_ : ((P^(2^Fintype.card ι):ℕ):ℝ) / N ≤ δ)
      (_ : ∀ j, ((Fintype.card ι*N:ℕ):ℝ) ≤ δ*M j)
      (_ : ∀ j k, ((2*C j k:ℕ):ℝ) ≤ δ*L j k)
      (_ : ∀ j k, m j k ∣ D j) (_ : ∀ j k, 0 < m j k)
      (s : J → κ → Finset ι) (A : J → κ → (τ → ℤ) →+ ℤ) (c : J → κ → ℤ)
      (f : J → κ → Finset ι → ℤ → ℝ)
      (_ : ∀ j k, ∀ T ∈ (s j k).powerset.erase ∅, ∀ n, |f j k T n| ≤ 1)
      (_ : ∀ j k z, |e396_grid_scale_form (D j) (m j k) (A j k)
        (e396_grid_vec (N := N) z)| ≤ C j k) (coeff : J → ℝ),
    let F (j : J) := e396_grid_divisor (m j) (L j) (s j) (A j) (c j) (f j)
    let R (j : J) := e396_grid_pad_ratio τ (D j) (M j) H
    ∑ q, w q *
      |e396_grid_sampled τ H (r q) (fun x => ∑ j, (if q ∈ U j then coeff j else 0) * F j x) -
        𝔼 b : τ → Fin H, ∑ j, coeff j * F j (e396_grid_vec b)| ≤
      ∑ j, |coeff j| *
        (e396_grid_mask_mass (D j) (M j) H (m j) (A j) (c j) * (ε + (1 - e396_grid_keep w (U j))) +
          (R j-1) * ((P:ℝ)^Fintype.card τ+1)) := by
  obtain ⟨δ,hδ,T⟩ := e396_grid_deleted_uniform ι κ τ hε
  refine ⟨δ,hδ,?_⟩
  intro Q J _ _ d _ D M H N P _ _ _ _ L C m _ hH w hw hs r hd hi hP hmax U hc hU hρ
    hM hN hpad haux hm hp s A c f hb hC coeff F R
  exact e396_grid_mixed_bound H hw r coeff U F (fun j =>
    T (hH j) w hw hs r hd hi hP hmax (U j) (hc j) (hU j) (hρ j)
      (hM j) hN (hpad j) (haux j) (hm j) (hp j) (s j) (A j) (c j) (f j) (hb j) (hC j))

end
end

               
section
open Finset Function
open scoped BigOperators Classical

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_difference (P : Finset ℕ) (A : ℝ)
    (z b : ℤ → ℝ) (n : ℤ) : ℝ :=
  A * (∑ p ∈ P, if (p:ℤ) ∣ n then z (n / (p:ℤ)) else 0) - b n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_difference_drop (P : Finset ℕ) (A : ℝ)
    (z b : ℤ → ℝ) (q : ℕ) (n : ℤ) : ℝ :=
  e396_grid_difference P A z b n - A * (if (q:ℤ) ∣ n then z (n / (q:ℤ)) else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_cube_error (d H : ℕ) (P : Finset ℕ) (A : ℝ)
    (z b : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑ q ∈ P, (q:ℝ)⁻¹ *
    |(if hq : q ≠ 0 then
          letI : NeZero q := ⟨hq⟩
          e396_grid_sampled (Option (Fin d ⊕ Fin d)) H (e396_grid_residue (Fin d) q n)
            (e396_grid_cube (Fin d) (e396_grid_difference_drop P A z b q) n)
       else 0) -
        𝔼 x : Option (Fin d ⊕ Fin d) → Fin H,
          e396_grid_cube (Fin d) (e396_grid_difference P A z b) n (e396_grid_vec x)|
end

                    
section
open Finset Filter Topology

section
variable {w : E396Window} {P : ℕ → Finset ℕ} {B : ℕ → ℕ}

                                                                          
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_harm_count (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ X in w.base, ∀ t : ℤ,
      w.avg X (fun n => ((e396_pcount P X (n+t)).descFactorial k:ℝ)) ≤ M := by
  classical
  let ι := Σ _ : Unit, Fin k
  obtain ⟨C,hC⟩ := hp.mass
  refine ⟨2 + C ^ Fintype.card ι, ?_⟩
  filter_upwards [hw, w.cofinal hB.le, w.cofinal (eventually_gt_atTop 0),
    w.cofinal (hB.eventually (eventually_ge_atTop 1)), hp.prime,
    hp.small (2 * Fintype.card ι + 1), hC] with X hwX hXB hX hBX hprime hsmall hmass t
  let Q : ι → Finset ℕ := fun _ => P X
  have he (n : ℤ) : ((e396_pcount P X (n+t)).descFactorial k : ℝ) =
      ∑ q ∈ e396_count_tuples Q, e396_count_test q (fun _ => t) n := by
    simpa only [Fintype.prod_unique] using e396_count_factorial_expand
      (ι := Unit) (fun _ => P) (fun _ => k) X (fun _ => t) n
      (fun i j _ _ _ _ _ => Subsingleton.elim i j)
  simp_rw [he]
  rw [hwX]
  have hu := e396_count_uniform (H := 1) hX hXB hBX Q (fun _ => t)
    (fun _ => hprime) (by decide) (by rw [one_pow]; exact hX) (fun _ => hsmall)
  have hc : (∑ q ∈ e396_count_tuples Q, e396_count_mass q) ≤ C ^ Fintype.card ι := by
    calc
      _ ≤ ∑ q ∈ Fintype.piFinset Q, e396_count_mass q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => e396_count_mass_nn _)
      _ = ∏ i, ∑ p ∈ Q i, (p:ℝ)⁻¹ := (prod_univ_sum Q (fun _ p => (p:ℝ)⁻¹)).symm
      _ ≤ _ := by
        rw [← card_univ, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun _ _ => hmass)
  exact (sub_le_iff_le_add.mp (le_of_abs_le hu)).trans (add_le_add (by simp) hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_harm_power (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ X in w.base, ∀ t : ℤ,
      w.avg X (fun n => (e396_pcount P X (n+t):ℝ)^k) ≤ M := by
  obtain ⟨C,hC⟩ := hp.grid_harm_count hw hB k
  refine ⟨2^(k-1) * (C + (k:ℝ)^k),?_⟩
  filter_upwards [hC] with X hc t
  let a := fun n => ((e396_pcount P X (n+t)).descFactorial k:ℝ)
  let b := fun _ : ℤ => (k:ℝ)^k
  calc
    _ ≤ w.avg X (((2:ℝ)^(k-1)) • (a+b)) := w.mono _ (fun n => e396_count_power _ _)
    _ ≤ _ := by
      rw [map_smul,map_add,smul_eq_mul,show w.avg X b = (k:ℝ)^k from w.const_avg _ _]
      exact mul_le_mul_of_nonneg_left (add_le_add (hc t) le_rfl) (by positivity)
end


                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_diff_drop_bound (P : ℕ → Finset ℕ) (X : ℕ) (hp : ∀ p ∈ P X, Nat.Prime p)
    (A : ℝ) (z b : ℤ → ℝ) {Z D : ℝ} (hz : ∀ n, |z n| ≤ Z) (hb : ∀ n, |b n| ≤ D)
    (q : ℕ) (hq : q ∈ P X) (n : ℤ) :
    |e396_grid_difference_drop (P X) A z b q ((q:ℤ)*n)| ≤
      |A| * Z * (e396_pcount P X n:ℝ) + D := by
  let S := ((P X).erase q).filter (fun p : ℕ => (p:ℤ) ∣ (q:ℤ)*n)
  have hc : S.card ≤ e396_pcount P X n := by
    refine card_le_card ?_
    intro p h
    obtain ⟨hp',hd⟩ := mem_filter.mp h
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp'
    have hnd : ¬ (p:ℤ) ∣ (q:ℤ) := by
      rw [Int.natCast_dvd_natCast]
      exact fun he => hne ((Nat.prime_dvd_prime_iff_eq (hp p hp') (hp q hq)).mp he)
    exact mem_filter.mpr ⟨hp',((Nat.prime_iff_prime_int.mp (hp p hp')).dvd_mul.mp hd).resolve_left hnd⟩
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (hz 0)
  rw [e396_grid_difference_drop, e396_grid_difference, ← sum_erase_add _ _ hq,
    mul_add, add_sub_right_comm, add_sub_cancel_right, ← sum_filter]
  refine (abs_sub _ _).trans (add_le_add ?_ (hb _))
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  calc
    _ ≤ ∑ _p ∈ S, Z := sum_le_sum (fun _ _ => hz _)
    _ = Z * (S.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hZ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_harm_moment_all {w : E396Window} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) {B : ℕ → ℕ} (hw : w.harmonic B) (hB : lowDigitLong id B)
    (A : ℝ) {z b : w.A} (hz : w.bounded z) (hb : w.bounded b) (k : ℕ) :
    ∃ M:ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X, ∀ t : ℤ,
      w.avg X (fun n => |e396_grid_difference_drop (P X) A (z.val X) (b.val X) q
        ((q:ℤ)*(n+t))| ^ k) ≤ M := by
  obtain ⟨Z,hZ⟩ := hz
  obtain ⟨D,hD⟩ := hb
  obtain ⟨M,hM⟩ := hp.grid_harm_power hw hB k
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0)
  refine ⟨2^(k-1) * ((|A| * Z)^k * M + D^k), ?_⟩
  filter_upwards [hp.prime,hM] with X hprime hm q hq t
  let a := fun n => (e396_pcount P X (n+t):ℝ)^k
  let d := fun _ : ℤ => D^k
  calc
    _ ≤ w.avg X (((2:ℝ)^(k-1)) • (((|A| * Z)^k) • a + d)) := by
      apply w.mono
      intro n
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, a, d, ← mul_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (e396_grid_diff_drop_bound P X hprime A _ _ (hZ X) (hD X) q hq (n+t)) k).trans
        (add_pow_le (by positivity) hD0 k)
    _ ≤ _ := by
      rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,
        show w.avg X d = D^k from w.const_avg _ _]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hm t) (by positivity)) le_rfl) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_harm_moment {w : E396Window} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) {B : ℕ → ℕ} (hw : w.harmonic B) (hB : lowDigitLong id B)
    (A : ℝ) {z b : w.A} (hz : w.bounded z) (hb : w.bounded b) (k : ℕ) :
    ∃ M:ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X, ∀ t : ℤ, |t| ≤ X →
      w.avg X (fun n => |e396_grid_difference_drop (P X) A (z.val X) (b.val X) q
        ((q:ℤ)*(n+t))| ^ k) ≤ M := by
  obtain ⟨M,hM⟩ := hp.grid_harm_moment_all hw hB A hz hb k
  exact ⟨M,hM.mono (fun _ h q hq t _ => h q hq t)⟩
end

                  
section
open Filter Topology Finset

variable {w : E396Window} {B M : ℕ → ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cut_limit {W : Type*} (A : (W → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f g z : W → ℝ) {C : ℝ} (hC : 0 < C) (h : ∀ n, C * |f n - g n| ≤ z n) :
    C * |A f - A g| ≤ A z := by
  rw [← map_sub,← abs_of_pos hC,← abs_mul,
    ← smul_eq_mul,← map_smul,abs_le]
  have hh (n : W) : |C * (f n - g n)| ≤ z n := by
    rw [abs_mul,abs_of_pos hC]; exact h n
  constructor
  · rw [neg_le,← map_neg]
    apply hA
    intro n
    exact (neg_le_abs _).trans (hh n)
  · apply hA
    intro n
    exact (le_abs_self _).trans (hh n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cut_number {u x C : ℝ} (hu : |u| ≤ x) (_hC : 0 < C) :
    C * |u - if |u| ≤ C then u else 0| ≤ x^2 := by
  split
  · simp [sq_nonneg]
  · rw [sub_zero]
    nlinarith only [not_le.mp ‹_›, abs_nonneg u, hu, pow_le_pow_left₀ (abs_nonneg u) hu 2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_change_dominated (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (T : ℕ → ℕ → ℤ → ℝ) (Z : w.A)
    (hT : ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ n : ℤ,
      |T p X n| ≤ Z.val X ((p:ℤ)*n))
    (hM₂ : ∃ K : ℝ, ∀ᶠ X in w.base, ∀ p ∈ P X, w.avg X (fun n => |T p X n|^2) ≤ K)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) :
    Tendsto (fun X =>
      w.avg X (fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0) -
      ∑ p ∈ P X, (p:ℝ)⁻¹ * w.avg X (T p X)) w.base (𝓝 0) := by
  obtain ⟨K,hK⟩ := hM₂
  let V := hp.array hw h
  have ht := (w.limit (Z^2*V)).add ((hp.mass_tendsto hw h).mul_const K)
  let N := w.E (Z^2*V) + w.E V * K
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let C := (|N|+1)*2 / ε
  have hC : 0 < C := by unfold C; positivity
  have hl : N < |N| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  let F (p X : ℕ) (n : ℤ) := if |T p X n| ≤ C then T p X n else 0
  have hb : ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ n : ℤ, |F p X n| ≤ C :=
    Eventually.of_forall fun _ _ _ n => by unfold F; split; assumption; simp [hC.le]
  have hg := hp.sample_change hw h F hC.le hb hsize hM
  filter_upwards [hT,hK,ht.eventually (gt_mem_nhds hl),
    Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε)] with X htX hk ht' hg'
  rw [Real.dist_eq,sub_zero] at hg' ⊢
  let L (f : ℕ → ℕ → ℤ → ℝ) (n : ℤ) :=
    ∑ p ∈ P X, if (p:ℤ) ∣ n then f p X (n / (p:ℤ)) else 0
  have hL : C * |w.avg X (L T) - w.avg X (L F)| ≤ w.avg X ((Z^2*V).val X) := by
    refine e396_cut_limit _ (w.mono X) _ _ _ hC fun n => ?_
    unfold L
    simp only [← sum_filter, ← sum_sub_distrib]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hC.le) ?_
    rw [mul_sum]
    let S := (P X).filter (fun p : ℕ => (p:ℤ) ∣ n)
    refine le_trans (b := ∑ _p ∈ S, (Z.val X n)^2) (sum_le_sum ?_) ?_
    · intro p hP
      obtain ⟨h1,h2⟩ := mem_filter.mp hP
      have hh := htX p h1 (n / (p:ℤ))
      rw [Int.mul_ediv_cancel' h2] at hh
      exact e396_cut_number hh hC
    · change _ ≤ (Z.val X n)^2 * (S.card:ℝ)
      rw [sum_const,nsmul_eq_mul,mul_comm]
  let R (f : ℕ → ℕ → ℤ → ℝ) := ∑ p ∈ P X, (p:ℝ)⁻¹ * w.avg X (f p X)
  have hR : C * |R T - R F| ≤ e396_pmass P X * K := by
    unfold R e396_pmass
    rw [← sum_sub_distrib,sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hC.le) ?_
    rw [mul_sum]
    refine sum_le_sum fun p hP => ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹),mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hk p hP)) (by positivity)
    refine e396_cut_limit _ (w.mono X) _ _ _ hC fun n => ?_
    exact e396_cut_number le_rfl hC
  have hs : C * (|w.avg X (L T) - w.avg X (L F)| + |R T - R F|) < |N| + 1 := by
    rw [mul_add]
    exact (add_le_add hL hR).trans_lt ht'
  have he : |w.avg X (L T) - w.avg X (L F)| + |R T - R F| < ε/2 := by
    rw [← mul_lt_mul_iff_right₀ hC]
    exact hs.trans_eq (by unfold C; field_simp)
  have he₁ : |w.avg X (L F) - R F| < ε/2 := hg'
  change |w.avg X (L T) - R T| < ε
  have ha := abs_sub_le (w.avg X (L T)) (w.avg X (L F)) (R T)
  have hh := abs_sub_le (w.avg X (L F)) (R F) (R T)
  rw [abs_sub_comm (R F) (R T)] at hh
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.off_pointwise (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (b : w.A) (X : ℕ) (n : ℤ) :
    let A := (w.E (hp.array hw h))⁻¹
    let T (q X : ℕ) (m : ℤ) := e396_grid_difference_drop (P X) A (z.val X) (b.val X) q
      ((q:ℤ)*m) * z.val X m
    (hp.off hw h z hz - b * hp.sample hw h z hz).val X n =
      A * ∑ q ∈ P X, if (q:ℤ) ∣ n then T q X (n / (q:ℤ)) else 0 := by
  intro A T
  let F (q : ℕ) := if (q:ℤ) ∣ n then z.val X (n / (q:ℤ)) else 0
  have ht (q : ℕ) :
      (if (q:ℤ) ∣ n then T q X (n / (q:ℤ)) else 0) =
      (A * ∑ p ∈ P X, F p) * F q - b.val X n * F q - A * (F q)^2 := by
    by_cases hq : (q:ℤ) ∣ n
    · simp only [T,e396_grid_difference_drop,e396_grid_difference,Int.mul_ediv_cancel' hq,
        F,ite_eq_left hq]
      ring
    simp [F,hq]
  have hs : (hp.sample hw h (z^2) (w.unit_sq z hz)).val X n =
      A * ∑ p ∈ P X, F p ^ 2 := by
    rw [hp.sample_apply]
    simp only [F,A,ite_pow,zero_pow (by decide : 2 ≠ 0),Subalgebra.coe_pow,Pi.pow_apply]
  have hv : (hp.sample hw h z hz).val X n = A * ∑ p ∈ P X, F p := rfl
  change (hp.off hw h z hz).val X n - b.val X n * (hp.sample hw h z hz).val X n = _
  rw [hp.off_apply,hs,hv]
  simp only [ht,sum_sub_distrib,← mul_sum]
  unfold A
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.off_of_drop (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (b : w.A) (hb : 0 ≤ b ∧ b ≤ 1)
    (hL : 0 < w.E (hp.array hw h))
    (hc : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * |w.avg X (fun n =>
      e396_grid_difference_drop (P X) (w.E (hp.array hw h))⁻¹ (z.val X) (b.val X) q
        ((q:ℤ)*n) * z.val X n)|) w.base (𝓝 0)) :
    w.E (hp.off hw h z hz) = w.E (b * hp.sample hw h z hz) := by
  let A := (w.E (hp.array hw h))⁻¹
  let V := hp.sample hw h z hz
  let Z := V+b+A • (1:w.A)
  let T (q X : ℕ) (n : ℤ) := e396_grid_difference_drop (P X) A (z.val X) (b.val X) q
        ((q:ℤ)*n) * z.val X n
  have hn : 0 ≤ A := inv_nonneg.mpr hL.le
  have hz₀ (X : ℕ) (n : ℤ) : |z.val X n| ≤ 1 :=
    (abs_of_nonneg (show 0 ≤ z.val X n from hz.1 X n)).le.trans (hz.2 X n)
  have hT : ∀ᶠ X in w.base, ∀ q ∈ P X, ∀ n : ℤ,
      |T q X n| ≤ Z.val X ((q:ℤ)*n) := by
    refine Eventually.of_forall fun X q _ n => ?_
    let u := (q:ℤ)*n
    have hu : 0 ≤ V.val X u := (hp.sample_bounds hw h z hz).1 X u
    have hbu : 0 ≤ b.val X u := hb.1 X u
    unfold T
    rw [abs_mul]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (hz₀ X n)) ?_
    change |(V.val X u - b.val X u) - A * (if (q:ℤ) ∣ u then z.val X (u/q) else 0)| ≤
      V.val X u + b.val X u + A*1
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [abs_of_nonneg hu,abs_of_nonneg hbu] using (abs_sub (V.val X u) (b.val X u))
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (by split; exact hz₀ _ _; simp) hn
  obtain ⟨K,hK⟩ := hp.grid_harm_moment_all hw h A (w.unit_bdd z hz) (w.unit_bdd b hb) 2
  have hm : ∀ᶠ X in w.base, ∀ q ∈ P X, w.avg X (fun n => |T q X n|^2) ≤ K := by
    filter_upwards [hK] with X hk q hq
    refine le_trans (w.mono X ?_) (hk q hq 0)
    intro n
    dsimp only [T]
    rw [abs_mul,add_zero]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (abs_nonneg _) (hz₀ X n)) _
  have ht := hp.sample_change_dominated hw h T Z hT ⟨K,hm⟩ hsize hM
  have hc' : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * w.avg X (T q X)) w.base (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc)
    refine Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun q _ => ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)⁻¹)]
  have hu := (ht.add hc').const_mul A
  simp only [sub_add_cancel,zero_add,mul_zero] at hu
  rw [← sub_eq_zero,← map_sub]
  refine tendsto_nhds_unique (w.limit _) (hu.congr fun X => ?_)
  rw [← smul_eq_mul,← map_smul]
  congr 1
  funext n
  exact (hp.off_pointwise hw h z hz b X n).symm
end

               
section
open Finset
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_length (H q : ℕ) := (H-1)/q + 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_length_pos (H q : ℕ) : 0 < e396_grid_length H q := Nat.succ_pos _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_length_iff {H q n : ℕ} (hH : 0 < H) (hq : 0 < q) :
    n < e396_grid_length H q ↔ q*n < H := by
  rw [e396_grid_length, Nat.lt_succ_iff,Nat.le_div_iff_mul_le hq, Nat.mul_comm]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_length_bounds {H q : ℕ} (hH : 0 < H) (hq : 0 < q) :
    H ≤ q * e396_grid_length H q ∧ q * e396_grid_length H q < H+q := by
  constructor
  · exact le_of_not_gt (fun he => (lt_irrefl _ ((e396_grid_length_iff hH hq).mpr he)))
  · have hi := (e396_grid_length_iff (n := (H-1)/q) hH hq).mp (Nat.lt_succ_self _)
    rw [e396_grid_length, Nat.mul_succ]
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_insert {H q : ℕ} (hH : 0 < H) (hq : 0 < q) {ι : Type}
    (a : ι → Fin (e396_grid_length H q)) (i : ι) : Fin H :=
  ⟨q * (a i).val, (e396_grid_length_iff hH hq).mp (a i).isLt⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_insert_inj {H q : ℕ} (hH : 0 < H) (hq : 0 < q) {ι : Type} :
    Function.Injective (e396_grid_insert (ι := ι) hH hq) := by
  intro a b he
  funext i
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq (congrArg (fun z => (z i).val) he))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_insert_range {H q : ℕ} (hH : 0 < H) (hq : 0 < q) {ι : Type}
    (b : ι → Fin H) :
    b ∈ Set.range (e396_grid_insert hH hq) ↔ ∀ i, q ∣ (b i).val := by
  constructor
  · rintro ⟨a,rfl⟩ i
    exact dvd_mul_right _ _
  intro hb
  refine ⟨fun i => ⟨(b i).val / q, (e396_grid_length_iff hH hq).mpr ?_⟩,?_⟩
  · rw [Nat.mul_div_cancel' (hb i)]
    exact (b i).isLt
  · exact funext fun i => Fin.ext (Nat.mul_div_cancel' (hb i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_option (ι α : Type) : (Option ι → α) ≃ α × (ι → α) where
  toFun f := (f none,fun i => f (some i))
  invFun x := fun t => t.elim x.1 x.2
  left_inv f := by funext t; cases t <;> rfl
  right_inv x := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_option_avg {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (F : (Option ι → α) → ℝ) :
    (𝔼 b, F b) = 𝔼 t, 𝔼 b : ι → α, F (fun i => i.elim t b) := by
  rw [Fintype.expect_equiv (e396_grid_option ι α) F
    (fun x => F (fun i => i.elim x.1 x.2)) (fun b => by
      congr 1; funext i; cases i <;> rfl), ← univ_product_univ,Finset.expect_product]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_subsum {ι : Type} [Fintype ι] [DecidableEq ι] {H q : ℕ}
    (hH : 0 < H) (hq : 0 < q)
    (F : (ι → Fin H) → ℝ) :
    (𝔼 b : ι → Fin H, if (∀ i, q ∣ (b i).val) then (q:ℝ)^(Fintype.card ι) * F b else 0) =
      ((q:ℝ) * e396_grid_length H q / H)^(Fintype.card ι) *
        (𝔼 a : ι → Fin (e396_grid_length H q), F (e396_grid_insert hH hq a)) := by
  have he : (∑ b : ι → Fin H, if (∀ i, q ∣ (b i).val) then (q:ℝ)^(Fintype.card ι) * F b else 0) =
      (q:ℝ)^(Fintype.card ι) *
      (∑ a : ι → Fin (e396_grid_length H q), F (e396_grid_insert hH hq a)) := by
    rw [mul_sum]
    symm
    apply Fintype.sum_of_injective (e396_grid_insert hH hq) (e396_grid_insert_inj hH hq)
    · intro b hb
      exact ite_eq_right (mt (e396_grid_insert_range hH hq b).mpr hb)
    · intro a
      rw [ite_eq_left ((e396_grid_insert_range hH hq _).mp ⟨a,rfl⟩)]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,he]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow,mul_pow]
  have hl := e396_grid_length_pos H q
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_sum_avg {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (F : (ι ⊕ ι → α) → ℝ) :
    (𝔼 b, F b) = 𝔼 x, 𝔼 y, F ((Equiv.sumArrowEquivProdArrow ι ι α).symm (x,y)) := by
  rw [Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow ι ι α) F
    (fun z => F ((Equiv.sumArrowEquivProdArrow ι ι α).symm z)) (fun b => by simp),
    ← univ_product_univ,Finset.expect_product]
end
end

                  
section
open Finset
open scoped BigOperators Classical
noncomputable section

variable (ι : Type) [Fintype ι] [DecidableEq ι] {H q : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_ordinary (H : ℕ) (g : ℤ → ℝ) (n : ℤ) :
    (𝔼 b : Option (ι ⊕ ι) → Fin H, e396_grid_cube ι g n (e396_grid_vec b)) =
      𝔼 t : Fin H, e396_fejer ι H (fun _ => g) (n+t.val) := by
  rw [e396_grid_option_avg]
  apply Finset.expect_congr rfl
  intro t _
  rw [e396_grid_sum_avg,e396_fejer_fin]
  simp only [e396_grid_cube,e396_grid_vec,Option.elim_none,Option.elim_some,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    e396_box_corner,apply_ite Fin.val,apply_ite Nat.cast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_qslice (hH : 0 < H) (hq : 0 < q)
    (g : ℤ → ℝ) (n : ℤ) (t : Fin H) (ht : (q:ℤ) ∣ n+t.val) :
    (𝔼 a : ι ⊕ ι → Fin (e396_grid_length H q),
       e396_grid_cube ι g n (e396_grid_vec (fun i => i.elim t (e396_grid_insert hH hq a)))) =
    e396_fejer ι (e396_grid_length H q) (fun _ z => g (q*z)) ((n+t.val)/q) := by
  rw [e396_grid_sum_avg,e396_fejer_fin]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.prod_congr rfl
  intro T _
  simp only [e396_grid_vec,Option.elim_none,Option.elim_some,e396_grid_insert,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    mul_add,Int.mul_ediv_cancel' ht,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [hi,e396_box_corner]

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_residue_iff [NeZero q] (n : ℤ) (t : Fin H) (b : ι ⊕ ι → Fin H) :
    (fun i : Option (ι ⊕ ι) => ((i.elim t b).val:ZMod q)) = e396_grid_residue ι q n ↔
      (q:ℤ) ∣ n+t.val ∧ ∀ i, q ∣ (b i).val := by
  have ht : (q:ℤ) ∣ n+t.val ↔ (t.val:ZMod q) = -(n:ZMod q) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast,add_comm,eq_neg_iff_add_eq_zero]
  rw [ht]
  constructor
  · intro he
    exact ⟨congrFun he none,fun i => (ZMod.natCast_eq_zero_iff _ _).mp (congrFun he (some i))⟩
  rintro ⟨ht',hb⟩
  funext i
  cases i with
  | none => exact ht'
  | some i => exact (ZMod.natCast_eq_zero_iff _ _).mpr (hb i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_fejer_ratio (k H q : ℕ) : ℝ := ((q:ℝ) * e396_grid_length H q / H)^k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pull (q : ℕ) (F : ℤ → ℝ) (n : ℤ) : ℝ :=
  if (q:ℤ) ∣ n then (q:ℝ) * F (n/q) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_sample_identity [NeZero q] (hH : 0 < H)
    (g : ℤ → ℝ) (n : ℤ) :
    e396_grid_sampled (Option (ι ⊕ ι)) H (e396_grid_residue ι q n)
      (e396_grid_cube ι g n) =
    e396_grid_fejer_ratio (2*Fintype.card ι) H q * 𝔼 t : Fin H,
      e396_grid_pull q (e396_fejer ι (e396_grid_length H q) (fun _ z => g (q*z))) (n+t.val) := by
  have hq : 0 < q := NeZero.pos _
  rw [e396_grid_sampled,e396_grid_option_avg,mul_expect]
  apply Finset.expect_congr rfl
  intro t _
  let F (b : ι ⊕ ι → Fin H) := e396_grid_cube ι g n (e396_grid_vec (fun i => i.elim t b))
  have hc : (Fintype.card (Option (ι ⊕ ι) → ZMod q):ℝ) =
      (q:ℝ)^(Fintype.card (ι ⊕ ι)) * q := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_option,Nat.cast_pow,pow_succ]
  by_cases ht : (q:ℤ) ∣ n+t.val
  · have hh (b : ι ⊕ ι → Fin H) :
        (e396_grid_weight (e396_grid_residue ι q n)
          (fun i : Option (ι ⊕ ι) => ((i.elim t b).val:ZMod q)) + 1) * F b =
        (q:ℝ) * (if (∀ i, q ∣ (b i).val) then (q:ℝ)^(Fintype.card (ι ⊕ ι)) * F b else 0) := by
      rw [e396_grid_weight,sub_add_cancel,hc,e396_grid_residue_iff]
      simp only [ht,true_and]
      split <;> ring
    unfold F at hh
    simp only [hh, ← Finset.mul_expect,e396_grid_pull,ite_eq_left ht]
    rw [e396_grid_subsum hH hq F]
    unfold F
    rw [e396_grid_qslice ι hH hq g n t ht]
    rw [e396_grid_fejer_ratio,Fintype.card_sum,two_mul,mul_left_comm]
  · simp only [e396_grid_pull,mul_zero,e396_grid_weight,
      sub_add_cancel,e396_grid_residue_iff,ht,false_and,ite_false,zero_mul,Finset.expect_eq_sum_div_card,sum_const_zero,zero_div]
end
end

               
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_shiftAvg (H : ℕ) (F : ℤ → ℝ) (n : ℤ) := 𝔼 t : Fin H, F (n+t.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_shift_finite {X B H q : ℕ} (hX : 0 < X) (hB : X ≤ B) (hH : 0 < H)
    (hq : 0 < q) (hsmall : H*q ≤ X)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : ∀ F, A F = lowDigitRAvg X B (fun n : ℕ => F n))
    {K : ℝ} (hK : 0 < K) (F : ℤ → ℝ) (hF : ∀ n, |F n| ≤ q*K) :
    |A (e396_grid_shiftAvg H F) - A F| ≤ 2*K / lowDigitHarm X B := by
  let G (n : ℤ) := F n / (q*K)
  have hc : 0 < (q:ℝ)*K := by positivity
  have hg (n : ℤ) : |G n| ≤ 1 := by
    unfold G
    rw [abs_div,abs_of_pos hc,div_le_one hc]
    exact hF n
  have hs (j : ℕ) :
      |A G - A (fun n => G (n+j))| ≤ j * (2 * lowDigitWeightAB X B X) := by
    simp only [hA]
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Nat.cast_succ,add_mul,one_mul]
      refine (abs_sub_le _ (lowDigitRAvg X B (fun n => G (n+j))) _).trans (add_le_add ih ?_)
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm 1 (j:ℤ)] using
        e396_harm_shift_step hX hB (fun n => G (n+j)) (fun _ => hg _)
  have hi (j : Fin H) : |A (fun n => F (n+j.val)) - A F| ≤ 2*K / lowDigitHarm X B := by
    have hh : F = ((q:ℝ)*K) • G := funext (fun n => (mul_div_cancel₀ _ hc.ne').symm)
    have hh' : (fun n => F (n+j.val)) = ((q:ℝ)*K) • (fun n => G (n+j.val)) :=
      funext (fun n => (mul_div_cancel₀ _ hc.ne').symm)
    rw [hh',hh,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
      abs_of_pos hc,abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (hs j.val) hc.le).trans ?_
    have hj : (j.val:ℝ)*q ≤ X := by
      exact_mod_cast (Nat.mul_le_mul_right q j.isLt.le).trans hsmall
    have ht : (j.val:ℝ)*q*(X:ℝ)⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv,div_le_one (by positivity)]
    calc
      _ = ((j.val:ℝ)*q*(X:ℝ)⁻¹) * (2*K / lowDigitHarm X B) := by unfold lowDigitWeightAB; ring
      _ ≤ _ := mul_le_of_le_one_left (div_nonneg (by positivity) (lowDigitHarm_nonneg _ _)) ht
  have : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  have he : A (e396_grid_shiftAvg H F) = 𝔼 t : Fin H, A (fun n => F (n+t.val)) :=
    e396_map_expect A univ (fun t : Fin H => fun n => F (n+t.val))
  have he' : A (e396_grid_shiftAvg H F) - A F =
      𝔼 t : Fin H, (A (fun n => F (n+t.val)) - A F) := by
    rw [expect_sub_distrib,Fintype.expect_const,he]
  rw [he']
  exact (Finset.abs_expect_le _ _).trans (expect_le univ_nonempty (fun t _ => hi t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pull_finite {X B H q M : ℕ} (hX : 0 < X) (hB : X ≤ B) (hH : 0 < H)
    (hq : 0 < q) (hsmall : H*q ≤ X) (hM : q ≤ M)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : ∀ F, A F = lowDigitRAvg X B (fun n : ℕ => F n))
    {K : ℝ} (hK : 0 < K) (F : ℤ → ℝ) (hF : ∀ n, |F n| ≤ K) :
    |A (e396_grid_shiftAvg H (e396_grid_pull q F)) - A F| ≤
      2*K / lowDigitHarm X B + 2*K * ((1+Real.log ((M:ℝ)+1)) / lowDigitHarm X B) := by
  refine (abs_sub_le _ (A (e396_grid_pull q F)) _).trans (add_le_add
    (e396_grid_shift_finite hX hB hH hq hsmall A hA hK _ ?_) ?_)
  · intro n
    rw [e396_grid_pull]
    split
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ))]
      exact mul_le_mul_of_nonneg_left (hF _) (by positivity)
    · rw [abs_zero]
      positivity
  let G (n : ℤ) := if (q:ℤ) ∣ n then F (n/q) else 0
  have he : e396_grid_pull q F = (q:ℝ) • G := by
    funext n
    simp [e396_grid_pull,G,mul_ite]
  have hq' : 0 < (q:ℝ) := by positivity
  have hi := e396_sample_bound hX hB hq F hK.le hF
  have hj := mul_le_mul_of_nonneg_left hi hq'.le
  rw [← abs_of_pos hq',← abs_mul,abs_of_pos hq',mul_sub,mul_inv_cancel_left₀ hq'.ne',
    mul_inv_cancel_left₀ hq'.ne'] at hj
  rw [he,map_smul,smul_eq_mul,hA,hA]
  refine hj.trans ?_
  have hle : (q:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hM.trans (Nat.le_succ M)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (Real.log_le_log hq' hle)) (lowDigitHarm_nonneg _ _)) (by positivity)
end
end
