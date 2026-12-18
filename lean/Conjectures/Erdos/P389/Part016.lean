import Conjectures.Erdos.P389.Part015


              
section
open Finset Function
open scoped BigOperators Classical

section

variable {τ κ : Type} {D M H : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pack (hD : D*M ≤ 2*H) (z : (τ → Fin D) × (τ → Fin M)) : τ → Fin (2*H) :=
  fun i => ⟨(z.1 i).val + D * (z.2 i).val, by
    calc
      _ < D + D * (z.2 i).val := Nat.add_lt_add_right (z.1 i).isLt _
      _ = D * ((z.2 i).val+1) := by ring
      _ ≤ D * M := Nat.mul_le_mul_left D (z.2 i).isLt
      _ ≤ _ := hD⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pack_z (hD : D*M ≤ 2*H) (z : (τ → Fin D) × (τ → Fin M)) :
    e396_grid_vec (e396_grid_pack hD z) = e396_grid_join z.1 z.2 := by
  funext i
  simp [e396_grid_pack, e396_grid_vec, e396_grid_join]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pack_inj (hD : D*M ≤ 2*H) [NeZero D] :
    Injective (e396_grid_pack (τ := τ) hD) := by
  intro x y he
  have ha (i : τ) : (x.1 i).val + D * (x.2 i).val = (y.1 i).val + D * (y.2 i).val :=
    congrArg Fin.val (congrFun he i)
  have hu (i : τ) : (x.1 i).val = (y.1 i).val := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.1 i).isLt,
      Nat.mod_eq_of_lt (y.1 i).isLt] using congrArg (· % D) (ha i)
  apply Prod.ext
  · exact funext fun i => Fin.ext (hu i)
  · funext i
    have h := ha i
    rw [hu i] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos D) (Nat.add_left_cancel h))

variable [Fintype τ] [DecidableEq τ] [NeZero D] [NeZero M] [NeZero H]

                                                                   
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mask_enlarge (hD : D*M ≤ 2*H)
    {m : κ → ℕ} (hm : ∀ j, m j ∣ D)
    (A : κ → (τ → ℤ) →+ ℤ) (c : κ → ℤ) :
    e396_grid_mask_mass D M H m A c ≤
      2^Fintype.card τ * 𝔼 b : τ → Fin (2*H), e396_grid_mask m A c (e396_grid_vec b) := by
  let G (b : τ → Fin (2*H)) := e396_grid_mask m A c (e396_grid_vec b)
  have he := e396_grid_transfer_nonneg
    (e := fun _ : Unit => e396_grid_pack (τ := τ) hD)
    (fun _ => e396_grid_pack_inj hD)
    (f := fun z => e396_grid_mask m A c (e396_grid_vec z.1))
    (g := fun _ b => G b) (fun _ _ => (e396_grid_mask_bounds _ _ _ _).1)
    (fun _ z => by simp only [G, e396_grid_pack_z, e396_grid_mask_join hm])
  simp only [← univ_product_univ, Finset.expect_product, Fintype.expect_const] at he
  unfold e396_grid_mask_mass
  refine (mul_le_mul_of_nonneg_left he
    (show 0 ≤ e396_grid_pad_ratio τ D M H by unfold e396_grid_pad_ratio; positivity)).trans_eq ?_
  rw [← mul_assoc, e396_grid_pad_ratio_eq]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_pow]
  have hd := NeZero.pos D
  have hm := NeZero.pos M
  have hh := NeZero.pos H
  field_simp

end

section

variable {τ J : Type} [Fintype τ] [DecidableEq τ] [Fintype J]
    {D M : J → ℕ} {H : ℕ} [∀ j, NeZero (D j)] [∀ j, NeZero (M j)] [NeZero H]

                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mask_total {κ : Type} (hD : ∀ j, D j*M j ≤ 2*H)
    {m : J → κ → ℕ} (hm : ∀ j k, m j k ∣ D j)
    (A : J → κ → (τ → ℤ) →+ ℤ) (c : J → κ → ℤ) (coeff : J → ℝ) :
    ∑ j, |coeff j| * e396_grid_mask_mass (D j) (M j) H (m j) (A j) (c j) ≤
      2^Fintype.card τ * 𝔼 b : τ → Fin (2*H),
        ∑ j, |coeff j| * e396_grid_mask (m j) (A j) (c j) (e396_grid_vec b) := by
  rw [expect_sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_expect, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e396_grid_mask_enlarge (hD j) (hm j) (A j) (c j))
    (abs_nonneg _)

end
end

              
section
open Finset Function
open scoped BigOperators Classical

section

variable {V Q J : Type} [Fintype V] [Fintype Q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_allowed (d : Q → ℕ) (m : J → ℕ) (u : V → J) : Set Q :=
  {q | ∀ v, m (u v) ≠ d q}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_period (m : J → ℕ) (u : V → J) : ℕ := ∏ v, m (u v)

omit [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_period_pos {m : J → ℕ} (hm : ∀ j, 0 < m j) (u : V → J) :
    0 < e396_grid_period m u := prod_pos fun _ _ => hm _

omit [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_period_divides (m : J → ℕ) (u : V → J) (v : V) :
    m (u v) ∣ e396_grid_period m u :=
  dvd_prod_of_mem _ (mem_univ v)

omit [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_period_le {m : J → ℕ} {P : ℕ} (hm : ∀ j, m j ≤ P) (u : V → J) :
    e396_grid_period m u ≤ P^Fintype.card V := by
  rw [← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => hm _)

omit [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_period_coprime {m : J → ℕ} {d : Q → ℕ}
    (hm : ∀ j, m j = 1 ∨ (m j).Prime) (hd : ∀ q, (d q).Prime) (u : V → J)
    (q : Q) (hq : q ∈ e396_grid_allowed d m u) :
    (e396_grid_period m u).Coprime (d q) := by
  unfold e396_grid_period
  apply Nat.coprime_prod_left_iff.mpr
  intro v _
  rcases hm (u v) with h|h
  · rw [h]; exact Nat.coprime_one_left _
  · exact (Nat.coprime_primes h (hd q)).mpr (hq v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_keep_lower {d : Q → ℕ} (hi : Injective d) (m : J → ℕ)
    (u : V → J) {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ q, w q ≤ ρ) :
    1 - e396_grid_keep w (e396_grid_allowed d m u) ≤ Fintype.card V * ρ := by
  let U := e396_grid_allowed d m u
  let E (v : V) (q : Q) : ℝ := if m (u v) = d q then w q else 0
  have hn (v : V) (q : Q) : 0 ≤ E v q := by unfold E; split; exact hw _; exact le_rfl
  have hb (v : V) : ∑ q, E v q ≤ ρ := by
    by_cases h : ∃ q, m (u v) = d q
    · obtain ⟨q,hq⟩ := h
      rw [sum_eq_single_of_mem q (mem_univ _) ?_]
      · simpa only [E, hq, ite_true] using ha q
      · intro t _ ht
        exact ite_eq_right (fun hc => ht (hi (hc.symm.trans hq)))
    · push Not at h
      simpa only [E, h, ↓reduceIte, sum_const_zero] using hρ
  have he := e396_grid_keep_sum w U (T := fun _ => 1)
  simp only [mul_one] at he
  calc
    _ = ∑ q, (w q - w q * (if q ∈ U then (1:ℝ) else 0)) := by
      rw [sum_sub_distrib, hs, he]; rfl
    _ ≤ ∑ q, ∑ v, E v q := by
      refine sum_le_sum fun q _ => ?_
      by_cases hq : q ∈ U
      · rw [ite_eq_left hq, mul_one, sub_self]
        exact sum_nonneg fun _ _ => hn _ _
      · rw [ite_eq_right hq, mul_zero, sub_zero]
        change ¬∀ v, m (u v) ≠ d q at hq
        push Not at hq
        obtain ⟨v,hv⟩ := hq
        have h := single_le_sum (f := fun i => E i q) (fun i _ => hn i q) (mem_univ v)
        rw [show E v q = w q from ite_eq_left hv] at h
        exact h
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun v _ => hb v)

end
end

                  
section
open Finset Function
open scoped BigOperators Classical

section

variable {P H D : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_round (hD : 0 < D) (hle : D ≤ H) :
    H ≤ D * (H/D + 1) ∧ D * (H/D + 1) ≤ H + D ∧ D * (H/D + 1) ≤ 2*H := by
  rw [Nat.mul_add, Nat.mul_one]
  have h := Nat.mod_add_div H D
  have hm := Nat.mod_lt H hD
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_scaled {τ : Type} {N m C : ℕ}
    (A : (τ → ℤ) →+ ℤ) (h : ∀ z, |A (e396_grid_vec (N := N) z)| ≤ C)
    (z : τ → Fin N) :
    |e396_grid_scale_form D m A (e396_grid_vec z)| ≤ ((D/m*C:ℕ):ℤ) := by
  simp only [e396_grid_scale_form, AddMonoidHom.smul_apply, smul_eq_mul, abs_mul,
    Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h z) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_scaled_aux {m L G N : ℕ} (hm : 0 < m) (hmD : m ∣ D)
    (hL : H ≤ m*L) (h : (2*(G*N))*D*P ≤ G*2*H) :
    2*(D/m*(G*N))*P ≤ 2*G*L := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = 2*(G*N)*(m*(D/m))*P := by ring
    _ = 2*(G*N)*D*P := by rw [Nat.mul_div_cancel' hmD]
    _ ≤ G*2*H := h
    _ ≤ G*2*(m*L) := Nat.mul_le_mul_left _ hL
    _ = _ := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_small_params {R k G : ℕ} (hP : 0 < P) (hD : 0 < D)
    (hDR : D ≤ P^R) (hH : P^(2*R+2) ≤ H) (hk : k ≤ G) (hG : 0 < G)
    {δ : ℝ} (hδ : ((2*G:ℕ):ℝ) ≤ δ*P) :
    ((P^R:ℕ):ℝ) / (H / D + 1:ℕ) ≤ δ ∧
    ((P^R:ℕ):ℝ) / (P^(R+1):ℕ) ≤ δ ∧
    ((k*P^(R+1):ℕ):ℝ) ≤ δ*(H / D + 1:ℕ) ∧
    ∀ m L : ℕ, 0 < m → m ∣ D → H ≤ m*L →
      ((2*(D/m*(G*P^(R+1))):ℕ):ℝ) ≤ δ*L := by
  let M := H / D + 1
  let N := P^(R+1)
  have hDN : N*D*P ≤ H := by
    refine le_trans (Nat.mul_le_mul_right P (Nat.mul_le_mul_left N hDR)) ?_
    unfold N
    rw [← pow_add, ← pow_succ, show R+1+R+1=2*R+2 by omega]
    exact hH
  have hDH : D ≤ H :=
    hDR.trans ((Nat.pow_le_pow_right hP (by omega : R ≤ 2*R+2)).trans hH)
  have hM : N*P ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [show D*(N*P) = N*D*P by ring]
    exact hDN.trans (e396_grid_round hD hDH).1
  have h₀ : (1:ℝ) ≤ δ*P := by
    exact le_trans (by exact_mod_cast (show 1 ≤ 2*G by omega)) hδ
  have hδ₀ : 0 ≤ δ := nonneg_of_mul_nonneg_left (zero_le_one.trans h₀)
    (by exact_mod_cast hP : (0:ℝ)<P)
  have hm : 0 < M := Nat.succ_pos _
  have hn : 0 < N := by unfold N; positivity
  have hr : ((P^R:ℕ):ℝ) ≤ δ * N := by
    unfold N
    rw [pow_succ, Nat.cast_mul, mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) h₀
  refine ⟨(div_le_iff₀ (by positivity : (0:ℝ) < M)).mpr ?_,
    (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr hr, ?_, ?_⟩
  · have hh : N ≤ M := (Nat.le_mul_of_pos_right N hP).trans hM
    exact hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hδ₀)
  · calc
      _ ≤ ((2*G:ℕ):ℝ)*N := by
        exact_mod_cast Nat.mul_le_mul_right N (show k ≤ 2*G by omega)
      _ ≤ δ*P*N := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ ≤ δ*M := by
        rw [mul_assoc, mul_comm (P:ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hδ₀
  · intro m L hm hmD hL
    have hg : 2*(G*N)*D*P ≤ G*2*H := by
      rw [show 2*(G*N)*D*P = G*2*(N*D*P) by ring]
      exact Nat.mul_le_mul_left _ hDN
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hP : (0:ℝ)<P)
    calc
      _ ≤ ((2*G:ℕ):ℝ)*L := by exact_mod_cast e396_grid_scaled_aux hm hmD hL hg
      _ ≤ δ*P*L := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = _ := by ring

end
end

                  
section
open Finset Function
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_small_pow {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (t : ℕ) :
    (1+u)^t ≤ 1 + (2^t-1)*u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+u)
    have h₀ : 0 ≤ (2:ℝ)^t-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    nlinarith only [h, mul_nonneg (mul_nonneg h₀ hu) (sub_nonneg.mpr hu')]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_small_ratio (τ : Type) [Fintype τ] {D H : ℕ}
    (hD : 0 < D) (hle : D ≤ H) :
    e396_grid_pad_ratio τ D (H/D + 1) H - 1 ≤ 2^Fintype.card τ * ((D:ℝ)/H) := by
  have hH := hD.trans_le hle
  have hu : 0 ≤ (D:ℝ)/H := by positivity
  have hu' : (D:ℝ)/H ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ)<H)).mpr (by exact_mod_cast hle)
  have he : (D:ℝ)*((H/D + 1:ℕ):ℝ)/H ≤ 1 + (D:ℝ)/H := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<H), add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast (e396_grid_round hD hle).2.1
  unfold e396_grid_pad_ratio
  linarith only [hu, (pow_le_pow_left₀ (by positivity) he (Fintype.card τ)).trans
    (e396_grid_small_pow hu hu' _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_small_pad (τ : Type) [Fintype τ] {D H P R : ℕ}
    (hP : 0 < P) (hD : 0 < D) (hDR : D ≤ P^R)
    (hH : P^(2*R+Fintype.card τ+1) ≤ H) :
    (e396_grid_pad_ratio τ D (H/D + 1) H - 1) *
      ((P:ℝ)^Fintype.card τ + 1) ≤
      2^(Fintype.card τ+1) / (P:ℝ)^(R+1) := by
  let t := Fintype.card τ
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hDH : D ≤ H :=
    hDR.trans ((Nat.pow_le_pow_right hP (by omega : R ≤ 2*R+Fintype.card τ+1)).trans hH)
  have hhh := hD.trans_le hDH
  have hh : (P:ℝ)^(2*R+t+1) ≤ H := by exact_mod_cast hH
  calc
    _ ≤ 2^t * ((D:ℝ) / H) * ((P:ℝ)^t+1) :=
      mul_le_mul_of_nonneg_right (e396_grid_small_ratio τ hD hDH) (by positivity)
    _ ≤ 2^t * ((P:ℝ)^R / H) * (2*(P:ℝ)^t) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast hDR) (by positivity)) (by positivity))
        (by linarith only [one_le_pow₀ hp (n := t)]) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity : 0 < (P:ℝ)^(R+1))]
      calc
        _ = 2^(t+1) * ((P:ℝ)^(2*R+t+1) / H) := by
          rw [pow_add _ (2*R+t), pow_add _ (2*R), two_mul R, pow_add _ R R, pow_succ, pow_succ]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity : (0:ℝ) < H)).mpr hh)

end
end

               
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι κ J V τ : Type} [Fintype V] [DecidableEq V] [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_indicator (m : ℕ) (x : ℤ) : ℝ :=
  if (m:ℤ) ∣ x then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_envelope (m : J → ℕ) (coeff : J → ℝ) (x : ℤ) : ℝ :=
  ∑ j, |coeff j| * e396_grid_indicator (m j) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_coeff (coeff : J → ℝ) (u : V → J) : ℝ :=
  ∏ v, coeff (u v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_choose (m : J → ℕ) (u : V → J) (j : V × κ) : ℕ :=
  m (u j.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_hit (A : V → (τ → ℤ) →+ ℤ) (j : V × κ) : (τ → ℤ) →+ ℤ :=
  A j.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_const (c : V → ℤ) (j : V × κ) : ℤ := c j.1

omit [DecidableEq V] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_choose_mask [Nonempty κ] (m : J → ℕ) (u : V → J)
    (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ) (x : τ → ℤ) :
    e396_grid_mask (e396_grid_choose (κ := κ) m u)
        (e396_grid_hit A) (e396_grid_const c) x =
      ∏ v, e396_grid_indicator (m (u v)) (c v + A v x) := by
  by_cases h : ∀ v, (m (u v):ℤ) ∣ c v + A v x
  · have hh : ∀ j : V × κ, (e396_grid_choose m u j:ℤ) ∣
        e396_grid_const c j + e396_grid_hit A j x := fun j => h j.1
    simp [e396_grid_mask, hh, e396_grid_indicator, h]
  · obtain ⟨v,hv⟩ := not_forall.mp h
    obtain ⟨k⟩ := ‹Nonempty κ›
    have hh : ¬ ∀ j : V × κ, (e396_grid_choose m u j:ℤ) ∣
        e396_grid_const c j + e396_grid_hit A j x := fun h => hv (h (v,k))
    rw [prod_eq_zero (mem_univ v) (by simp [e396_grid_indicator, hv])]
    exact ite_eq_right hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_choose_total [Nonempty κ] (m : J → ℕ) (coeff : J → ℝ)
    (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ) (x : τ → ℤ) :
    ∑ u, |e396_grid_coeff coeff u| *
      e396_grid_mask (e396_grid_choose (κ := κ) m u)
        (e396_grid_hit A) (e396_grid_const c) x =
      ∏ v, e396_grid_envelope m coeff (c v + A v x) := by
  simp only [e396_grid_choose_mask, e396_grid_coeff, Finset.abs_prod, e396_grid_envelope,
    Fintype.prod_sum, Finset.prod_mul_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_coeff_total (coeff : J → ℝ) :
    ∑ u : V → J, |e396_grid_coeff coeff u| = (∑ j, |coeff j|)^Fintype.card V := by
  simpa only [e396_grid_coeff, Finset.abs_prod, prod_const, card_univ] using
    (Fintype.prod_sum (κ := fun _ : V => J) (fun _ j => |coeff j|)).symm

variable [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_superpose (m : J → ℕ) (coeff : J → ℝ)
    (L : J → κ → ℕ) (s : J → κ → Finset ι)
    (f : J → κ → Finset ι → ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑ j, coeff j * (e396_grid_indicator (m j) x * ∏ k,
    e396_interval_dual (s j k) (L j k) (f j k) (x / m j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_term (m : J → ℕ)
    (L : J → κ → ℕ) (s : J → κ → Finset ι)
    (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ)
    (f : J → κ → Finset ι → ℤ → ℝ) (u : V → J) (x : τ → ℤ) : ℝ :=
  e396_grid_divisor (e396_grid_choose m u) (fun j => L (u j.1) j.2)
    (fun j => s (u j.1) j.2) (e396_grid_hit A) (e396_grid_const c)
    (fun j => f (u j.1) j.2) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_product_expand (m : J → ℕ) (coeff : J → ℝ)
    (L : J → κ → ℕ) (s : J → κ → Finset ι)
    (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ)
    (f : J → κ → Finset ι → ℤ → ℝ) (x : τ → ℤ) :
    (∏ v, e396_grid_superpose m coeff L s f (c v + A v x)) =
      ∑ u, e396_grid_coeff coeff u * e396_grid_term m L s A c f u x := by
  simp only [e396_grid_superpose, Fintype.prod_sum, Finset.prod_mul_distrib,
    e396_grid_term, e396_grid_divisor, e396_grid_choose_mask, e396_grid_coeff]
  simp only [Fintype.prod_prod_type, e396_grid_choose, e396_grid_hit, e396_grid_const]

omit [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] [DecidableEq V] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_coeff_filter (coeff : J → ℝ) (U : Set J) (u : V → J) :
    e396_grid_coeff (fun j => if j ∈ U then coeff j else 0) u =
      if ∀ v, u v ∈ U then e396_grid_coeff coeff u else 0 := by
  by_cases h : ∀ v, u v ∈ U
  · simp [e396_grid_coeff, h]
  · have h' := h
    obtain ⟨v,hv⟩ := not_forall.mp h
    rw [ite_eq_right h']
    exact prod_eq_zero (mem_univ v) (by simp [hv])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_product_filter (m : J → ℕ) (coeff : J → ℝ)
    (L : J → κ → ℕ) (s : J → κ → Finset ι)
    (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ)
    (f : J → κ → Finset ι → ℤ → ℝ) (U : Set J) (x : τ → ℤ) :
    (∏ v, e396_grid_superpose m (fun j => if j ∈ U then coeff j else 0)
      L s f (c v + A v x)) =
      ∑ u, (if ∀ v, u v ∈ U then e396_grid_coeff coeff u else 0) *
        e396_grid_term m L s A c f u x := by
  simp only [e396_grid_product_expand, e396_grid_coeff_filter]

end
end

              
section
open Finset Function
open scoped BigOperators Classical

section

variable {κ τ Q J V : Type} [Fintype τ] [DecidableEq τ] [Fintype Q] [Fintype J]
    [Fintype V] [DecidableEq V] [Nonempty κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cost {P H : ℕ} (hP : 0 < P) [NeZero H] {d : Q → ℕ} (hi : Injective d)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ q, w q ≤ ρ) (hε : 0 < ε)
    (ht : Fintype.card V * ρ ≤ ε)
    {m : J → ℕ} (hp : ∀ j, 0 < m j) (hm : ∀ j, m j ≤ P)
    (hH : P^(2*Fintype.card V+Fintype.card τ+1) ≤ H)
    (coeff : J → ℝ) (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ) :
    let D (u : V → J) := e396_grid_period m u
    let M (u : V → J) := H/D u + 1
    let R (u : V → J) := e396_grid_pad_ratio τ (D u) (M u) H
    ∑ u, |e396_grid_coeff coeff u| *
        (e396_grid_mask_mass (D u) (M u) H (e396_grid_choose (κ := κ) m u)
          (e396_grid_hit A) (e396_grid_const c) * (ε + (1 - e396_grid_keep w (e396_grid_allowed d m u))) +
          (R u-1) * ((P:ℝ)^Fintype.card τ+1)) ≤
      (2*ε) * (2^Fintype.card τ * 𝔼 b : τ → Fin (2*H),
        ∏ v, e396_grid_envelope m coeff (c v + A v (e396_grid_vec b))) +
      (∑ j, |coeff j|)^Fintype.card V *
        (2^(Fintype.card τ+1) / (P:ℝ)^(Fintype.card V+1)) := by
  intro D M R
  let C (u : V → J) := e396_grid_mask_mass (D u) (M u) H
    (e396_grid_choose (κ := κ) m u) (e396_grid_hit A) (e396_grid_const c)
  have hD (u : V → J) : 0 < D u := e396_grid_period_pos hp u
  let : ∀ u, NeZero (D u) := fun u => ⟨(hD u).ne'⟩
  let : ∀ u, NeZero (M u) := fun u => ⟨(Nat.succ_pos _).ne'⟩
  have hDH (u : V → J) : D u ≤ H :=
    (e396_grid_period_le hm u).trans ((Nat.pow_le_pow_right hP
      (by omega : Fintype.card V ≤ 2*Fintype.card V+Fintype.card τ+1)).trans hH)

  have hC (u : V → J) : 0 ≤ C u := by
    unfold C e396_grid_mask_mass
    exact mul_nonneg (by unfold e396_grid_pad_ratio; positivity)
      (expect_nonneg fun _ _ => (e396_grid_mask_bounds _ _ _ _).1)
  have he := e396_grid_mask_total (D := D) (M := M) (H := H)
    (fun u => (e396_grid_round (hD u) (hDH u)).2.2)
    (m := e396_grid_choose (κ := κ) m)
    (fun u j => e396_grid_period_divides m u j.1)
    (fun _ => e396_grid_hit A) (fun _ => e396_grid_const c)
    (e396_grid_coeff coeff)
  simp only [e396_grid_choose_total] at he
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*ε)) _)
  rw [← e396_grid_coeff_total, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [mul_add, mul_left_comm (2*ε), mul_comm (2*ε)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith only [(e396_grid_keep_lower hi m u hw hs hρ ha).trans ht]) (hC u))
        (abs_nonneg _))
    (mul_le_mul_of_nonneg_left
      (e396_grid_small_pad τ hP (hD u) (e396_grid_period_le hm u) hH) (abs_nonneg _))

end
end

                   
section
open Finset Function
open scoped BigOperators Classical

section

variable (ι κ τ V : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype τ] [DecidableEq τ]
    [Fintype V] [DecidableEq V]

                                                                        
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_superpose_uniform (hV : Fintype.card V = 2^Fintype.card ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Q J : Type} [Fintype Q] [Fintype J] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {H P G : ℕ} [NeZero H] {L : J → κ → ℕ} [∀ j k, NeZero (L j k)]
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1)
      (r : ∀ q, τ → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : 0 < P) (_ : ∀ q, d q ≤ P)
      {ρ : ℝ} (_ : 0 ≤ ρ) (_ : ∀ q, w q ≤ ρ)
      (_ : Fintype.card V * ρ ≤ ε) (_ : Fintype.card V * ρ ≤ 1/2) (_ : 2*ρ ≤ δ)
      (_ : Fintype.card ι ≤ G) (_ : 0 < G) (_ : ((2*G:ℕ):ℝ) ≤ δ*P)
      (_ : P^(2*Fintype.card V+2) ≤ H) (_ : P^(2*Fintype.card V+Fintype.card τ+1) ≤ H)
      (m : J → ℕ) (_ : ∀ j, m j = 1 ∨ (m j).Prime) (_ : ∀ j, m j ≤ P)
      (_ : ∀ j k, H ≤ m j*L j k)
      (s : J → κ → Finset ι) (A : V → (τ → ℤ) →+ ℤ) (c : V → ℤ)
      (f : J → κ → Finset ι → ℤ → ℝ)
      (_ : ∀ j k T n, |f j k T n| ≤ 1)
      (_ : ∀ v z, |A v (e396_grid_vec (N := P^(Fintype.card V+1)) z)| ≤ ((G*P^(Fintype.card V+1):ℕ):ℤ))
      (coeff : J → ℝ),
    ∑ q, w q *
      |e396_grid_sampled τ H (r q) (fun x => ∏ v, e396_grid_superpose m
        (fun j => if m j ≠ d q then coeff j else 0) L s f (c v + A v x)) -
        𝔼 b : τ → Fin H, ∏ v, e396_grid_superpose m coeff L s f (c v + A v (e396_grid_vec b))| ≤
      (2*ε) * (2^Fintype.card τ * 𝔼 b : τ → Fin (2*H),
        ∏ v, e396_grid_envelope m coeff (c v + A v (e396_grid_vec b))) +
      (∑ j, |coeff j|)^Fintype.card V *
        (2^(Fintype.card τ+1) / (P:ℝ)^(Fintype.card V+1)) := by
  obtain ⟨δ,hδ,T⟩ := e396_grid_mixed_uniform ι (V × κ) τ hε
  refine ⟨δ,hδ,?_⟩
  intro Q J _ _ d _ H P G _ L _ w hw hs r hd hi hP hmax ρ hρ ha ht ht' hδ' hk hG hsize
    hH hH' m hm hm' hL s A c f hb hA coeff
  let R := Fintype.card V
  let N := P^(R+1)
  let D := e396_grid_period (V := V) m
  let M (u : V → J) := H/D u + 1
  let U := e396_grid_allowed (V := V) d m
  have hp (j : J) : 0 < m j := (hm j).elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos
  have hD (u : V → J) : 0 < D u := e396_grid_period_pos hp u
  have hDR (u : V → J) : D u ≤ P^R := e396_grid_period_le hm' u
  have hDH (u : V → J) : D u ≤ H :=
    (hDR u).trans ((Nat.pow_le_pow_right hP (by omega : R ≤ 2*R+2)).trans hH)
  have hU (u : V → J) : 1/2 ≤ e396_grid_keep w (U u) := by
    have hu : 1 - e396_grid_keep w (U u) ≤ 1/2 :=
      (e396_grid_keep_lower hi m u hw hs hρ ha).trans ht'
    linarith
  have hwU (u : V → J) (q : Q) : w q / e396_grid_keep w (U u) ≤ δ := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hU u))]
    exact le_trans (by linarith only [ha q,hδ'] : w q ≤ δ*(1/2))
      (mul_le_mul_of_nonneg_left (hU u) hδ.le)
  let : ∀ u, NeZero (D u) := fun u => ⟨(hD u).ne'⟩
  let : ∀ u, NeZero (M u) := fun u => ⟨(Nat.succ_pos _).ne'⟩
  let : NeZero N := ⟨(by unfold N; positivity : 0 < N).ne'⟩
  let L' (u : V → J) (j : V × κ) := L (u j.1) j.2
  let C (u : V → J) (j : V × κ) := D u / m (u j.1) * (G*N)
  let : ∀ u j, NeZero (L' u j) := fun u j => inferInstanceAs (NeZero (L (u j.1) j.2))
  have hpar (u : V → J) := e396_grid_small_params hP (hD u) (hDR u) hH hk hG hsize
  have hN := (e396_grid_small_params hP Nat.one_pos (one_le_pow₀ hP) hH hk hG hsize).2.1
  have he := T (J := V → J) (D := D) (M := M) (H := H) (N := N) (P := P)
    (L := L') (C := C) (m := e396_grid_choose m)
    (fun u => (e396_grid_round (hD u) (hDH u)).1) w hw hs r hd hi hP hmax U
    (e396_grid_period_coprime hm hd) (fun u => lt_of_lt_of_le (by norm_num) (hU u))
    (fun u q _ => hwU u q) (fun u => by rw [← hV]; exact (hpar u).1)
    (by rw [← hV]; exact hN) (fun u => (hpar u).2.2.1)
    (fun u j => (hpar u).2.2.2 _ _ (hp _) (e396_grid_period_divides m u j.1) (hL _ _))
    (fun u j => e396_grid_period_divides m u j.1) (fun _ _ => hp _)
    (fun u j => s (u j.1) j.2) (fun _ => e396_grid_hit A) (fun _ => e396_grid_const c)
    (fun u j => f (u j.1) j.2) (fun _ _ _ _ _ => hb _ _ _ _)
    (fun u j z => e396_grid_scaled (A j.1) (hA j.1) z) (e396_grid_coeff coeff)
  have he' := he.trans (e396_grid_cost (κ := κ) hP hi hw hs hρ ha hε ht hp hm' hH' coeff A c)
  have hh (q : Q) (u : V → J) :
      e396_grid_coeff (fun j => if m j ≠ d q then coeff j else 0) u =
        if q ∈ U u then e396_grid_coeff coeff u else 0 := by
    by_cases h : q ∈ U u
    · rw [ite_eq_left h]
      exact prod_congr rfl fun v _ => ite_eq_left (h v)
    · rw [ite_eq_right h]
      change ¬∀ v, m (u v) ≠ d q at h
      push Not at h
      obtain ⟨v,hv⟩ := h
      exact prod_eq_zero (mem_univ v) (ite_eq_right (not_not.mpr hv))
  simp only [e396_grid_product_expand, hh]
  exact he'

end
end

                  
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396GridBox (ι : Type) := Option (ι ⊕ ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_argument (T : Finset ι) : (E396GridBox ι → ℤ) →+ ℤ where
  toFun x := x none + ∑ i, if i ∈ T then x (some (.inr i)) else x (some (.inl i))
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, ← ite_add_ite, sum_add_distrib]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cube_eq (g : ℤ → ℝ) (n : ℤ) :
    e396_grid_cube ι g n = fun x => ∏ T, g (n + e396_grid_argument T x) := by
  ext x
  simp [e396_grid_cube, e396_grid_argument, add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_argument_bound {N : ℕ} (T : Finset ι) (z : E396GridBox ι → Fin N) :
    |e396_grid_argument T (e396_grid_vec z)| ≤ (((Fintype.card ι+1)*N:ℕ):ℤ) := by
  have hz (i : E396GridBox ι) : |e396_grid_vec z i| ≤ (N:ℤ) := by
    simpa [e396_grid_vec] using z i |>.isLt.le
  change |e396_grid_vec z none + ∑ i, if i ∈ T then e396_grid_vec z (some (.inr i))
    else e396_grid_vec z (some (.inl i))| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (hz none) (abs_sum_le_sum_abs _ _)).trans ?_)
  refine (add_le_add le_rfl (sum_le_sum (g := fun _ => (N:ℤ)) ?_)).trans ?_
  · intro i _; split <;> exact hz _
  · simp [Nat.cast_add, Nat.cast_mul, add_mul, add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_envelope_nonneg (m : J → ℕ) (coeff : J → ℝ) (n : ℤ) :
    0 ≤ e396_grid_envelope m coeff n := by
  refine sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ?_
  unfold e396_grid_indicator
  split <;> norm_num

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_prod_bound [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ ∑ i, f i^Fintype.card ι := by
  obtain ⟨i,hi,hu⟩ := exists_max_image univ f univ_nonempty
  have h := prod_le_prod₀ (s := univ) (fun j _ => hf j) hu
  rw [prod_const, card_univ] at h
  exact h.trans (single_le_sum (f := fun j => f j^Fintype.card ι)
    (fun j _ => pow_nonneg (hf j) _) hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_adapt_mean {H k : ℕ} [NeZero H] (W : ℤ → ℝ) {K : ℝ}
    (hK : ∀ n : ℤ, (𝔼 b : Fin H, W (n+b.val)^k) ≤ K) (n : ℤ) (T : Finset ι) :
    (𝔼 b : E396GridBox ι → Fin H, W (n + e396_grid_argument T (e396_grid_vec b))^k) ≤ K := by
  let e := Equiv.piOptionEquivProd (α := ι ⊕ ι) (β := fun _ => Fin H)
  let f (b : E396GridBox ι → Fin H) := W (n + e396_grid_argument T (e396_grid_vec b))^k
  have he := Fintype.expect_equiv e.symm (fun p => f (e.symm p)) f (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, expect_comm] at he
  refine he.symm.trans_le (Finset.expect_le univ_nonempty ?_)
  intro z _
  let t : ℤ := ∑ i, if i ∈ T then ((z (.inr i)).val:ℤ) else ((z (.inl i)).val:ℤ)
  refine le_trans (le_of_eq ?_) (hK (n+t))
  refine expect_congr rfl fun b _ => ?_
  change W (n + ((b.val:ℤ) + t))^k = W (n + t + b.val)^k
  rw [add_comm (b.val:ℤ) t, add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_envelope_bound {H : ℕ} [NeZero H]
    (m : J → ℕ) (coeff : J → ℝ) {K : ℝ}
    (hK : ∀ n : ℤ, (𝔼 b : Fin H, e396_grid_envelope m coeff (n+b.val)^(Fintype.card (Finset ι))) ≤ K)
    (n : ℤ) :
    (𝔼 b : E396GridBox ι → Fin H, ∏ T, e396_grid_envelope m coeff
      (n + e396_grid_argument T (e396_grid_vec b))) ≤ Fintype.card (Finset ι) * K := by
  refine (expect_le_expect (fun _ _ => e396_grid_prod_bound _ (fun _ =>
    e396_grid_envelope_nonneg _ _ _))).trans ?_
  rw [expect_sum_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun T _ => e396_grid_adapt_mean (e396_grid_envelope m coeff) hK n T)

end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cutoff (R t G : ℕ) {c B ε η δ : ℝ} (hc : 0 ≤ c)
    (hε : 0 < ε) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      R * (c/N) ≤ η ∧ R * (c/N) ≤ 1/2 ∧ 2*(c/N) ≤ δ ∧
      ∀ P : ℕ, N ≤ P → ((2*G:ℕ):ℝ) ≤ δ*P ∧
        ∀ x : ℝ, 0 ≤ x → x ≤ B*P → x^R * (2^(t+1) / (P:ℝ)^(R+1)) ≤ ε := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he : ∀ᶠ P : ℕ in atTop, ((2*G:ℕ):ℝ) ≤ δ*P ∧ B^R * 2^(t+1) / (P:ℝ) ≤ ε := by
    filter_upwards [ht.eventually (eventually_ge_atTop (((2*G:ℕ):ℝ)/δ)),
        (ht.const_div_atTop (B^R * 2^(t+1))).eventually (gt_mem_nhds hε)] with P h g
    exact ⟨(div_le_iff₀' hδ).mp h,g.le⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  have h₁ : Tendsto (fun n : ℕ => R * (c/n)) atTop (𝓝 0) := by
    simpa using (ht.const_div_atTop c).const_mul (R:ℝ)
  have h₂ : Tendsto (fun n : ℕ => 2 * (c/n)) atTop (𝓝 0) := by
    simpa using (ht.const_div_atTop c).const_mul 2
  obtain ⟨N,hN,h₃,h₄,h₅,h₆⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_ge_atTop M).and ((h₁.eventually (gt_mem_nhds hη)).and
      ((h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
        (h₂.eventually (gt_mem_nhds hδ)))))).exists
  refine ⟨N,hN,h₄.le,h₅.le,h₆.le,?_⟩
  intro P hP
  obtain ⟨hu,hv⟩ := hM P (h₃.trans hP)
  have hp := hN.trans_le hP
  refine ⟨hu,fun x hx h => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h R) (by positivity)).trans ?_
  rw [mul_pow,pow_succ (P:ℝ)]
  exact le_trans (le_of_eq (by field_simp)) hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_power (ι : Type) [Fintype ι] {P H : ℕ} (hP : 0 < P)
    (hH : P^(10*2^Fintype.card ι) ≤ H) :
    P^(2*Fintype.card (Finset ι)+2) ≤ H ∧
    P^(2*Fintype.card (Finset ι)+Fintype.card (E396GridBox ι)+1) ≤ H := by
  have he := Nat.lt_two_pow_self (n := Fintype.card ι)
  simp only [Fintype.card_finset, E396GridBox, Fintype.card_option, Fintype.card_sum]
  exact ⟨(Nat.pow_le_pow_right hP (by omega)).trans hH,
    (Nat.pow_le_pow_right hP (by omega)).trans hH⟩

end
end

              
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

                                                                           
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_cube_uniform {c K ε : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (B : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {Q J : Type} [Fintype Q] [Fintype J] {d : Q → ℕ} [∀ q, NeZero (d q)]
      {H P : ℕ} [NeZero H] {L : J → κ → ℕ} [∀ j k, NeZero (L j k)]
      (w : Q → ℝ) (_ : ∀ q, 0 ≤ w q) (_ : ∑ q, w q = 1)
      (r : ∀ q, E396GridBox ι → ZMod (d q)) (_ : ∀ q, (d q).Prime) (_ : Injective d)
      (_ : N ≤ P) (_ : ∀ q, d q ≤ P) (_ : ∀ q, N ≤ d q) (_ : ∀ q, w q ≤ c / d q)
      (_ : P^(10*2^Fintype.card ι) ≤ H)
      (m : J → ℕ) (_ : ∀ j, m j = 1 ∨ (m j).Prime) (_ : ∀ j, m j ≤ P)
      (_ : ∀ j k, H ≤ m j*L j k)
      (s : J → κ → Finset ι) (f : J → κ → Finset ι → ℤ → ℝ)
      (_ : ∀ j k T n, |f j k T n| ≤ 1) (coeff : J → ℝ)
      (_ : (∑ j, |coeff j|) ≤ B*P)
      (_ : ∀ n : ℤ, (𝔼 b : Fin (2*H),
         e396_grid_envelope m coeff (n+b.val)^(Fintype.card (Finset ι))) ≤ K)
      (n : ℤ),
    ∑ q, w q *
      |e396_grid_sampled (E396GridBox ι) H (r q)
        (e396_grid_cube ι (e396_grid_superpose m
          (fun j => if m j ≠ d q then coeff j else 0) L s f) n) -
        𝔼 b : E396GridBox ι → Fin H, e396_grid_cube ι
          (e396_grid_superpose m coeff L s f) n (e396_grid_vec b)| ≤ ε := by
  let R := Fintype.card (Finset ι)
  let t := Fintype.card (E396GridBox ι)
  let G := Fintype.card ι + 1
  let η := (ε/2) / (2 * (2^t * (R * K)))
  have hR : 0 < R := Fintype.card_pos
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,T⟩ := e396_grid_superpose_uniform ι κ (E396GridBox ι) (Finset ι)
    Fintype.card_finset hη
  obtain ⟨N,hN,ht,ht',hδ',hcut⟩ := e396_grid_cutoff R t G (B := B) hc (half_pos hε) hη hδ
  refine ⟨N,?_⟩
  intro Q J _ _ d _ H P _ L _ w hw hs r hd hi hP hmax hmin hw' hH m hm hm' hL s f hb coeff
    hcoeff hmean n
  have hp := hN.trans_le hP
  obtain ⟨hsize,hpadding⟩ := hcut P hP
  obtain ⟨hH₁,hH₂⟩ := e396_grid_power ι hp hH
  have ha (q : Q) : w q ≤ c / N :=
    (hw' q).trans (div_le_div_of_nonneg_left hc (by positivity) (by exact_mod_cast hmin q))
  have he := T (L := L) w hw hs r hd hi hp hmax (by positivity) ha ht ht' hδ'
    (Nat.le_succ _) (Nat.succ_pos _) hsize hH₁ hH₂ m hm hm' hL s e396_grid_argument
    (fun _ => n) f hb e396_grid_argument_bound coeff
  have hbound := e396_grid_envelope_bound (ι := ι) m coeff hmean n
  simp only [e396_grid_cube_eq]
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity))
      (hpadding _ (sum_nonneg (fun _ _ => abs_nonneg _)) hcoeff)).trans ?_)
  have heq : 2*η * (2^t * (R*K)) = ε/2 := by
    rw [mul_comm (2:ℝ) η, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  rw [heq, add_halves]

end
end

              
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_empty_test {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (hL : 0 < L) (g : Finset ι → ℤ → ℝ) (x : ℤ) :
    e396_interval_dual ∅ L g x = 1 := by
  let : NeZero L := ⟨hL.ne'⟩
  simp [e396_grid_test_fin]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396GridRepresented {w : E396Window} (d : ℕ) (h : ℕ → ℕ) (x : w.A) : Prop :=
  ∃ (J κ : Type) (_ : Fintype J) (_ : Fintype κ) (_ : Nonempty κ)
    (coeff : J → ℝ) (s : J → κ → Finset (Fin d))
    (f : ℕ → J → κ → Finset (Fin d) → ℤ → ℝ),
    (∀ X j k T n, |f X j k T n| ≤ 1) ∧
    ∀ X, 0 < h X → ∀ n : ℤ, x.val X n =
      ∑ j, coeff j * ∏ k, e396_interval_dual (s j k) (h X) (f X j k) n

variable {w : E396Window} {d : ℕ} {h : ℕ → ℕ} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396GridRepresented.word {κ : Type} [Fintype κ] (z : κ → w.A)
    (hz : ∀ i, w.Dual d (fun L => L = h) (z i)) :
    E396GridRepresented d h (∏ i, z i) := by
  unfold E396Window.Dual at hz
  choose s L f hL hb he using hz
  refine ⟨Unit, κ ⊕ Unit,inferInstance,inferInstance,inferInstance,fun _ => 1,
    fun _ => Sum.elim s (fun _ => ∅),
    fun X _ => Sum.elim (fun i => f i X) (fun _ _ _ => 0),?_,?_⟩
  · rintro X _ (i|u) T n
    · exact hb i X T n
    · simp
  · intro X hX n
    simp [Fintype.prod_sum_type, e396_grid_empty_test hX,w.eval_prod,he,hL]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396GridRepresented.zero :
    E396GridRepresented d h (0 : w.A) := by
  refine ⟨Empty,Unit,inferInstance,inferInstance,inferInstance,fun _ => 0,
    fun _ _ => ∅,fun _ _ _ _ _ => 0,by simp,?_⟩
  intro X hX n
  exact (Fintype.sum_empty _).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396GridRepresented.add (hx : E396GridRepresented d h x)
    (hy : E396GridRepresented d h y) : E396GridRepresented d h (x+y) := by
  obtain ⟨J,κ,fJ,fκ,nκ,a,s,f,hf,he⟩ := hx
  obtain ⟨I,τ,fI,fτ,nτ,b,t,g,hg,he'⟩ := hy
  refine ⟨J ⊕ I,κ ⊕ τ,inferInstance,inferInstance,inferInstance, Sum.elim a b,
    Sum.elim (fun j => Sum.elim (s j) (fun _ => ∅)) (fun i => Sum.elim (fun _ => ∅) (t i)),
    fun X => Sum.elim (fun j => Sum.elim (f X j) (fun _ _ _ => 0))
      (fun i => Sum.elim (fun _ _ _ => 0) (g X i)),?_,?_⟩
  · rintro X (j|i) (k|l) T n
    · exact hf X j k T n
    · simp
    · simp
    · exact hg X i l T n
  · intro X hX n
    change x.val X n + y.val X n = _
    simp [Fintype.sum_sum_type,Fintype.prod_sum_type,e396_grid_empty_test hX,he X hX,he' X hX]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396GridRepresented.smul (c : ℝ) (hx : E396GridRepresented d h x) :
    E396GridRepresented d h (c • x) := by
  obtain ⟨J,κ,fJ,fκ,nκ,a,s,f,hf,he⟩ := hx
  refine ⟨J,κ,fJ,fκ,nκ,fun j => c * a j,s,f,hf,?_⟩
  intro X hX n
  change c * x.val X n = _
  simp only [he X hX, mul_sum, mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_represented (hx : x ∈ w.duals d (fun L => L = h)) :
    E396GridRepresented d h x :=
  w.expand d _ (E396GridRepresented d h)
    (fun _ _ => E396GridRepresented.word) E396GridRepresented.zero
    (fun _ _ => E396GridRepresented.add) (fun c _ => E396GridRepresented.smul c) x hx

end
end

              
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {J I κ τ ι : Type} [Fintype J] [Fintype I] [Fintype κ] [Fintype τ]
    [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396GridPair (P : Finset ℕ) (J I : Type) := (P × J) ⊕ I

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pair_mod (P : Finset ℕ) : E396GridPair P J I → ℕ :=
  Sum.elim (fun pj => pj.1.val) (fun _ => 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pair_coeff (P : Finset ℕ) (A : ℝ) (a : J → ℝ) (b : I → ℝ) :
    E396GridPair P J I → ℝ :=
  Sum.elim (fun pj => A * a pj.2) (fun i => -b i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pair_length (P : Finset ℕ) (h H : ℕ) :
    E396GridPair P J I → κ ⊕ τ → ℕ :=
  Sum.elim (fun _ _ => h) (fun _ _ => H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pair_set (P : Finset ℕ) (s : J → κ → Finset ι) (t : I → τ → Finset ι) :
    E396GridPair P J I → κ ⊕ τ → Finset ι :=
  Sum.elim (fun pj => Sum.elim (s pj.2) (fun _ => ∅)) (fun i => Sum.elim (fun _ => ∅) (t i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pair_f (P : Finset ℕ) (f : J → κ → Finset ι → ℤ → ℝ)
    (g : I → τ → Finset ι → ℤ → ℝ) :
    E396GridPair P J I → κ ⊕ τ → Finset ι → ℤ → ℝ :=
  Sum.elim (fun pj => Sum.elim (f pj.2) (fun _ _ _ => 0))
    (fun i => Sum.elim (fun _ _ _ => 0) (g i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_sumword (a : J → ℝ) (s : J → κ → Finset ι)
    (f : J → κ → Finset ι → ℤ → ℝ) (h : ℕ) (n : ℤ) : ℝ :=
  ∑ j, a j * ∏ k, e396_interval_dual (s j k) h (f j k) n

variable (P : Finset ℕ) (A : ℝ) (a : J → ℝ) (b : I → ℝ) {h H : ℕ}
    (s : J → κ → Finset ι) (t : I → τ → Finset ι)
    (f : J → κ → Finset ι → ℤ → ℝ) (g : I → τ → Finset ι → ℤ → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_sum (hh : 0 < h) (hH : 0 < H) (α : ℕ → ℝ) (n : ℤ) :
    e396_grid_superpose (e396_grid_pair_mod P)
      (fun j => α (e396_grid_pair_mod P j) * e396_grid_pair_coeff P A a b j)
      (e396_grid_pair_length P h H) (e396_grid_pair_set P s t) (e396_grid_pair_f P f g) n =
      A * (∑ p ∈ P, α p * (if (p:ℤ) ∣ n then e396_grid_sumword a s f h (n/p) else 0)) -
        α 1 * e396_grid_sumword b t g H n := by
  simp only [e396_grid_superpose,Fintype.sum_sum_type,Fintype.sum_prod_type,
    e396_grid_pair_length,e396_grid_pair_set,e396_grid_pair_mod,e396_grid_pair_f,
    e396_grid_pair_coeff,Sum.elim_inl,Sum.elim_inr,Fintype.prod_sum_type,
    e396_grid_empty_test hh,e396_grid_empty_test hH,prod_const_one,mul_one,one_mul,
    e396_grid_indicator,Nat.cast_one,one_dvd,ite_true, Int.ediv_one,
    e396_grid_sumword,Finset.mul_sum,sub_eq_add_neg,← sum_neg_distrib]
  rw [← Finset.sum_coe_sort P]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro p _
    by_cases hd : (p.val:ℤ) ∣ n <;> simp only [hd,↓reduceIte,Finset.mul_sum,mul_zero,zero_mul,sum_const_zero]
    · refine sum_congr rfl fun j _ => ?_
      ring
  · intro i _; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_difference (hh : 0 < h) (hH : 0 < H) :
    e396_grid_superpose (e396_grid_pair_mod P) (e396_grid_pair_coeff P A a b)
      (e396_grid_pair_length P h H) (e396_grid_pair_set P s t) (e396_grid_pair_f P f g) =
      e396_grid_difference P A (e396_grid_sumword a s f h) (e396_grid_sumword b t g H) := by
  funext n
  simpa only [one_mul,e396_grid_difference] using
    e396_grid_pair_sum P A a b s t f g hh hH (fun _ => 1) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_drop (hh : 0 < h) (hH : 0 < H) (q : ℕ) (hq : q ∈ P)
    (hq' : q.Prime) :
    e396_grid_superpose (e396_grid_pair_mod P)
      (fun j => if e396_grid_pair_mod P j ≠ q then e396_grid_pair_coeff P A a b j else 0)
      (e396_grid_pair_length P h H) (e396_grid_pair_set P s t) (e396_grid_pair_f P f g) =
      e396_grid_difference_drop P A (e396_grid_sumword a s f h) (e396_grid_sumword b t g H) q := by
  funext n
  let α (p : ℕ) : ℝ := if p ≠ q then 1 else 0
  have he (p : ℕ) (x : ℝ) : α p * x = if p ≠ q then x else 0 := by
    unfold α; split <;> simp
  have he' (p : ℕ) (x : ℝ) : α p * x = x - (if p = q then x else 0) := by
    rw [he]; by_cases h : p = q <;> simp [h]
  have hsum := e396_grid_pair_sum P A a b s t f g hh hH α n
  rw [show (fun j => α (e396_grid_pair_mod P j) * e396_grid_pair_coeff P A a b j) =
       (fun j => if e396_grid_pair_mod P j ≠ q then e396_grid_pair_coeff P A a b j else 0)
       from funext fun _ => he _ _, show α 1 = 1 from ite_eq_left hq'.ne_one.symm,one_mul] at hsum
  simp only [he',Finset.sum_sub_distrib,Finset.sum_ite_eq',hq,ite_true] at hsum
  rw [hsum,e396_grid_difference_drop,e396_grid_difference]
  ring

end
end

                  
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {J I : Type} [Fintype J] [Fintype I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_mass (P : Finset ℕ) (A : ℝ) (a : J → ℝ) (b : I → ℝ) (u : ℕ → ℝ) :
    (∑ j, |e396_grid_pair_coeff P A a b j| * u (e396_grid_pair_mod P j)) =
      (|A| * ∑ j, |a j|) * (∑ p ∈ P, u p) + (∑ i, |b i|) * u 1 := by
  rw [← Finset.sum_coe_sort P]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,e396_grid_pair_coeff,e396_grid_pair_mod,
    Sum.elim_inl,Sum.elim_inr,abs_neg,abs_mul,Finset.mul_sum,Finset.sum_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_coeff_cost (P : Finset ℕ) (A : ℝ) (a : J → ℝ) (b : I → ℝ)
    {Q : ℕ} (hQ : 0 < Q) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Q) :
    (∑ j, |e396_grid_pair_coeff P A a b j|) ≤
      ((|A| * ∑ j, |a j|) + ∑ i, |b i|) * Q := by
  have he := e396_grid_pair_mass P A a b (fun _ => 1)
  simp only [mul_one,sum_const, nsmul_eq_mul] at he
  rw [he,add_mul]
  have hc : P.card ≤ Q := by
    have hu : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hp p h).1.pos,(hp p h).2⟩
    exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hQ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_envelope (P : ℕ → Finset ℕ) (X : ℕ) (A : ℝ) (a : J → ℝ) (b : I → ℝ)
    (n : ℤ) :
    e396_grid_envelope (e396_grid_pair_mod (P X)) (e396_grid_pair_coeff (P X) A a b) n =
      (|A| * ∑ j, |a j|) * (e396_pcount P X n:ℝ) + ∑ i, |b i| := by
  have he := e396_grid_pair_mass (P X) A a b (fun p => e396_grid_indicator p n)
  unfold e396_grid_envelope
  rw [he]
  simp [e396_grid_indicator, ← Finset.sum_filter,e396_pcount]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_mean (k : ℕ) (C A : ℝ) (a : J → ℝ) (b : I → ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ (P : ℕ → Finset ℕ) (X Q L : ℕ),
      (∀ p ∈ P X, p.Prime ∧ p ≤ Q) → e396_pmass P X ≤ C → 0 < L → Q^k ≤ L →
      ∀ n : ℤ, (𝔼 y : Fin L, e396_grid_envelope (e396_grid_pair_mod (P X))
        (e396_grid_pair_coeff (P X) A a b) (n+(y.val:ℤ))^k) ≤ K := by
  obtain ⟨K,hK,he⟩ := e396_grid_local_moment k C
  let U := |A| * ∑ j, |a j|
  let V := ∑ i, |b i|
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  refine ⟨2^(k-1) * (U^k * K + V^k) + 1,by positivity,?_⟩
  intro P X Q L hp hC hL hq n
  let : NeZero L := ⟨hL.ne'⟩
  simp only [e396_grid_pair_envelope]
  refine le_add_of_le_of_nonneg ?_ zero_le_one
  refine le_trans (expect_le_expect (fun y _ =>
    (add_pow_le) (mul_nonneg hu (Nat.cast_nonneg (e396_pcount P X (n+((y : Fin L).val:ℤ))))) hv k)) ?_
  simp only [mul_pow,← Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (he P X Q L hp hC hL hq n) (by positivity)) le_rfl) (by positivity)

end
end

                   
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_law (P : ℕ → Finset ℕ) (X : ℕ) (q : P X) : ℝ :=
  (q.val:ℝ)⁻¹ / e396_pmass P X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_law_spec {P : ℕ → Finset ℕ} {X : ℕ} {c : ℝ} (hc : 0 < c)
    (h : c ≤ e396_pmass P X) :
    (∀ q, 0 ≤ e396_grid_law P X q) ∧ (∑ q, e396_grid_law P X q = 1) ∧
    ∀ q, e396_grid_law P X q ≤ c⁻¹ / q.val := by
  have hh := hc.trans_le h
  unfold e396_grid_law
  refine ⟨fun _ => by positivity, ?_, ?_⟩
  · rw [← sum_div]
    conv_lhs => lhs; rw [show (∑ q : P X, (q.val:ℝ)⁻¹) = e396_pmass P X from
      Finset.sum_coe_sort (P X) (fun q => (q:ℝ)⁻¹)]
    exact div_self hh.ne'
  · intro q
    refine (div_le_div_of_nonneg_left (by positivity) hc h).trans_eq ?_
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_law_apply {P : ℕ → Finset ℕ} {X : ℕ}
    [∀ q : P X, NeZero q.val] {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hp : 0 < e396_pmass P X) (hu : e396_pmass P X ≤ C)
    (d H : ℕ) (A : ℝ) (z b : ℤ → ℝ) (n : ℤ)
    (he : ∑ q : P X, e396_grid_law P X q *
      |e396_grid_sampled (E396GridBox (Fin d)) H (e396_grid_residue (Fin d) q.val n)
        (e396_grid_cube (Fin d) (e396_grid_difference_drop (P X) A z b q.val) n) -
        𝔼 y : E396GridBox (Fin d) → Fin H, e396_grid_cube (Fin d)
          (e396_grid_difference (P X) A z b) n (e396_grid_vec y)| ≤ ε/C) :
    e396_grid_cube_error d H (P X) A z b n ≤ ε := by
  apply (div_le_div_iff_of_pos_right hp).mp
  refine le_trans (le_of_eq ?_) (he.trans (div_le_div_of_nonneg_left hε.le hp hu))
  unfold e396_grid_cube_error
  rw [← Finset.sum_coe_sort (P X), Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [dif_pos (NeZero.ne q.val),e396_grid_law,div_mul_eq_mul_div]

end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {J I : Type} (κ τ : Type) [Fintype J] [Fintype I] [Fintype κ] [Fintype τ]
    [Nonempty κ] [Nonempty τ]

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_uniform (d : ℕ) [Nonempty (Fin d)]
    {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε)
    (A : ℝ) (a : J → ℝ) (b : I → ℝ) :
    ∃ N : ℕ, ∀ (P : ℕ → Finset ℕ) (X H h : ℕ),
      c ≤ e396_pmass P X → e396_pmass P X ≤ C →
      (∀ p ∈ P X, p.Prime) → (∀ p ∈ P X, N < p) →
      (∀ p ∈ P X, p^(10*2^d) ≤ H) → (∀ p ∈ P X, H ≤ p*h) →
      ∀ (s : J → κ → Finset (Fin d)) (t : I → τ → Finset (Fin d))
        (f : J → κ → Finset (Fin d) → ℤ → ℝ) (g : I → τ → Finset (Fin d) → ℤ → ℝ),
      (∀ j k T n, |f j k T n| ≤ 1) → (∀ i l T n, |g i l T n| ≤ 1) →
      ∀ z y : ℤ → ℝ,
      (0 < h → z = e396_grid_sumword a s f h) → (0 < H → y = e396_grid_sumword b t g H) →
      ∀ n : ℤ, e396_grid_cube_error d H (P X) A z y n ≤ ε := by
  let R := Fintype.card (Finset (Fin d))
  let B := (|A| * ∑ j, |a j|) + ∑ i, |b i|
  obtain ⟨K,hK,hm⟩ := e396_grid_pair_mean R C A a b
  obtain ⟨N,T⟩ := e396_grid_cube_uniform (Fin d) (κ ⊕ τ)
    (inv_nonneg.mpr hc.le) hK B (div_pos hε hC)
  refine ⟨N,?_⟩
  intro P X H h hl hu hp hmin hmax hh s t f g hf hg z y hz hy n
  have hmass := hc.trans_le hl
  have hne : (P X).Nonempty := by
    by_contra he
    simp [e396_pmass,not_nonempty_iff_eq_empty.mp he] at hmass
  let Q := (P X).max' hne
  have hQ : Q ∈ P X := max'_mem _ _
  have hq := (hp Q hQ).pos
  have hQ' : ∀ p ∈ P X, p.Prime ∧ p ≤ Q :=
    fun p h => ⟨hp p h,le_max' _ _ h⟩
  have hH := (pow_pos hq _).trans_le (hmax _ hQ)
  have hh' : 0 < h := Nat.pos_of_mul_pos_left (hH.trans_le (hh Q hQ))
  rw [hz hh',hy hH]
  let : NeZero H := ⟨hH.ne'⟩
  let : NeZero h := ⟨hh'.ne'⟩
  let : ∀ q : P X, NeZero q.val := fun q => ⟨(hp q.val q.property).ne_zero⟩
  let : ∀ (j : E396GridPair (P X) J I) (k : κ ⊕ τ),
      NeZero (e396_grid_pair_length (P X) h H j k) := by
    rintro (j|i) _
    · exact ⟨hh'.ne'⟩
    · exact ⟨hH.ne'⟩
  have hmod (j : E396GridPair (P X) J I) : e396_grid_pair_mod (P X) j = 1 ∨
      (e396_grid_pair_mod (P X) j).Prime := by
    rcases j with ⟨p,j⟩|i
    · exact Or.inr (hp p.val p.property)
    · exact Or.inl rfl
  have hmod' (j : E396GridPair (P X) J I) : e396_grid_pair_mod (P X) j ≤ Q := by
    rcases j with ⟨p,j⟩|i
    · exact (hQ' p.val p.property).2
    · exact hq
  have hL (j : E396GridPair (P X) J I) (k : κ ⊕ τ) : H ≤
      e396_grid_pair_mod (P X) j * e396_grid_pair_length (P X) h H j k := by
    rcases j with ⟨p,j⟩|i
    · exact hh p.val p.property
    · exact (one_mul H).symm.le
  have hb (j : E396GridPair (P X) J I) (k : κ ⊕ τ) (U : Finset (Fin d)) (v : ℤ) :
      |e396_grid_pair_f (P X) f g j k U v| ≤ 1 := by
    rcases j with ⟨p,j⟩|i <;> rcases k with k|l
    · exact hf j k U v
    · simp [e396_grid_pair_f]
    · simp [e396_grid_pair_f]
    · exact hg i l U v
  obtain ⟨hw,hs,ha⟩ := e396_grid_law_spec hc hl
  have hpow : Q^(10*2^Fintype.card (Fin d)) ≤ H := by simpa using hmax _ hQ
  have hpow' : Q^R ≤ 2*H := by
    have hu : R ≤ 10*2^Fintype.card (Fin d) := by
      unfold R; rw [Fintype.card_finset]; omega
    exact (Nat.pow_le_pow_right hq hu).trans (hpow.trans (by omega))
  have he := T (Q := ↥(P X)) (d := Subtype.val) (H := H) (L := e396_grid_pair_length (P X) h H)
    (e396_grid_law P X) hw hs (fun q => e396_grid_residue (Fin d) q.val n)
    (fun q => hp q.val q.property) Subtype.val_injective (hmin Q hQ).le
    (fun q => (hQ' q.val q.property).2) (fun q => (hmin q.val q.property).le)
    ha hpow (e396_grid_pair_mod (P X)) hmod hmod' hL (e396_grid_pair_set (P X) s t)
    (e396_grid_pair_f (P X) f g) hb (e396_grid_pair_coeff (P X) A a b)
    (e396_grid_pair_coeff_cost _ _ _ _ hq hQ') (hm P X Q (2*H) hQ' hu (by positivity) hpow') n
  have hd (q : P X) := e396_grid_pair_drop (P X) A a b s t f g hh' hH q.val q.property
    (hp q.val q.property)
  simp only [hd,e396_grid_pair_difference (P X) A a b s t f g hh' hH] at he
  exact e396_grid_law_apply hC hε hmass hu d H A _ _ n he

end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

                                                                       
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_cube_error {w : E396Window} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) {d : ℕ} [Nonempty (Fin d)] {H h : ℕ → ℕ}
    (hP : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in w.base, c ≤ e396_pmass P X)
    (hH : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(10*2^d) ≤ H X)
    (hh : ∀ᶠ X in w.base, ∀ p ∈ P X, H X ≤ p * h X)
    {z b : w.A} (hz : z ∈ w.duals d (fun L => L = h))
    (hb : b ∈ w.duals d (fun L => L = H))
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ n : ℤ,
      e396_grid_cube_error d (H X) (P X) A (z.val X) (b.val X) n ≤ ε := by
  obtain ⟨c,hc,hl⟩ := hP
  obtain ⟨C,hu⟩ := hp.mass
  obtain ⟨J,κ,fJ,fκ,nκ,a,s,f,hf,he⟩ := E396Window.grid_represented hz
  obtain ⟨I,τ,fI,fτ,nτ,u,t,g,hg,he'⟩ := E396Window.grid_represented hb
  obtain ⟨N,T⟩ := e396_grid_pair_uniform κ τ d hc (by positivity : 0 < |C|+1) hε A a u
  filter_upwards [hl,hu,hp.prime,hp.grow N,hH,hh] with X h₁ h₂ h₃ h₄ h₅ h₆
  have hh' : e396_pmass P X ≤ |C|+1 :=
    h₂.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  exact T P X (H X) (h X) h₁ hh' h₃ h₄ h₅ h₆ s t (f X) (g X) (hf X) (hg X)
    (z.val X) (b.val X) (fun h => funext (he X h)) (fun h => funext (he' X h))
end

                    
section
open Finset Filter Topology

                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dvd_double {A d : ℕ} (hd : 0 < d) (ha : d ≤ A) :
    (1/4:ℝ) * (d:ℝ)⁻¹ ≤
      ∑ n ∈ Ico A (A*2), (n:ℝ)⁻¹ * (if d ∣ n then 1 else 0) := by
  let f (k : ℕ) := d * ((A-1)/d + 1 + k)
  have he (k : ℕ) (hk : k ∈ range (A/d)) : f k ∈ Ico A (A*2) := by
    have hu := Nat.mul_le_mul_left d (mem_range.mp hk)
    rw [Nat.mul_succ] at hu
    have hl := Nat.lt_mul_div_succ (A-1) hd
    rw [Nat.mul_add, Nat.mul_one] at hl
    have h₁ := Nat.mul_div_le (A-1) d
    have h₂ := Nat.mul_div_le A d
    unfold f
    rw [mul_add,mul_add,mul_one]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hA : 0 < A := hd.trans_le ha
  trans ∑ _k ∈ range (A/d), ((A:ℝ)*2)⁻¹
  · have hb : A ≤ 2*(A/d)*d := by
      have h := (Nat.one_le_div_iff hd).mpr ha
      rw [mul_comm _ d]
      exact (Nat.lt_mul_div_succ A hd).le.trans (Nat.mul_le_mul_left d (by omega))
    have hb' : (A:ℝ) ≤ 2*((A/d:ℕ):ℝ)*d := by exact_mod_cast hb
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
    linarith
  refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ ?_
  · intro j _ k _ hjk
    have h := Nat.eq_of_mul_eq_mul_left hd hjk
    omega
  · intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact he k hk
  · intro k hk
    have hd' : d ∣ f k := dvd_mul_right _ _
    rw [ite_eq_left hd',mul_one]
    obtain ⟨hl,hu⟩ := mem_Ico.mp (he k hk)
    exact inv_anti₀ (by exact_mod_cast hA.trans_le hl) (by exact_mod_cast hu.le)
  · intro n _ _
    split <;> positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dvd_dyadic {X d : ℕ} (hd : 0 < d) (hx : d ≤ X) (j : ℕ) :
    (j:ℝ) * (1/4) * (d:ℝ)⁻¹ ≤
      ∑ n ∈ Ico X (X*2^j), (n:ℝ)⁻¹ * (if d ∣ n then 1 else 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hl : X ≤ X*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : X*2^j ≤ X*2^j*2 := Nat.le_mul_of_pos_right _ (by decide)
    rw [pow_succ,← Nat.mul_assoc,Nat.cast_succ,add_mul,one_mul,add_mul,
      ← Finset.sum_Ico_consecutive _ hl hu]
    exact add_le_add ih (e396_dvd_double hd (hx.trans hl))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dvd_avg {X d : ℕ} (hd : 0 < d) (hx : d ≤ X)
    (hh : 0 < lowDigitHarm X (e396_B X)) :
    (1/4:ℝ) * (d:ℝ)⁻¹ ≤ lowDigitRAvg X (e396_B X) (fun n => if d ∣ n then 1 else 0) := by
  conv_rhs => simp only [lowDigitRAvg,lowDigitWeightAB,div_mul_eq_mul_div,← Finset.sum_div]
  rw [le_div_iff₀ hh,mul_comm (1/4 * _),← mul_assoc]
  have hs := (e396_harm_dyadic (hd.trans_le hx) (Nat.sqrt (Nat.log 2 X))).2
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1/4)) (by positivity))
      (e396_dvd_dyadic hd hx _)


                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_tuples (M : ℕ) (P : Finset ℕ) : Finset (Fin M → ℕ) :=
  Fintype.piFinset (fun _ => P)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tuple_prod (M : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ P, f p)^M = ∑ q ∈ e396_tuples M P, ∏ i, f (q i) := by
  simpa only [e396_tuples,prod_const,card_univ,Fintype.card_fin] using
    Finset.prod_univ_sum (κ:=fun _ : Fin M => ℕ) (fun _ => P) (fun _ p => f p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tuple_recip (M : ℕ) (P : Finset ℕ) :
    (∑ p ∈ P, (p:ℝ)⁻¹)^M = ∑ q ∈ e396_tuples M P, ((∏ i, q i : ℕ):ℝ)⁻¹ := by
  rw [e396_tuple_prod]
  simp only [Nat.cast_prod,prod_inv_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tuple_count (M n : ℕ) (P : Finset ℕ) :
    (∑ q ∈ e396_tuples M P, if (∏ i, q i) ∣ n then (1:ℝ) else 0) ≤
      ((P.filter (fun p => p ∣ n)).card:ℝ)^M := by
  rw [← Finset.sum_boole, e396_tuple_prod]
  refine sum_le_sum ?_
  intro q hq
  split
  · rename_i h
    exact le_of_eq (prod_eq_one (fun i hi =>
      ite_eq_left (dvd_trans (Finset.dvd_prod_of_mem q hi) h))).symm
  · exact prod_nonneg (fun _ _ => by split <;> norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_count_large_primes {t n D : ℕ} (ht : 1 < t) (hn : 0 < n) (hu : n ≤ t^D)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ t ≤ p) :
    (P.filter (fun p => p ∣ n)).card ≤ D := by
  let S := P.filter (fun p => p ∣ n)
  have hs : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hd,hn.ne'⟩
  apply (Nat.pow_le_pow_iff_right ht).mp
  calc
    t^S.card = ∏ _ ∈ S, t := (Finset.prod_const t).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (fun p hp => (hP p (mem_filter.mp hp).1).2)
    _ ≤ n := Nat.le_of_dvd hn (dvd_trans
      (prod_dvd_prod_of_subset _ _ (fun p => p) hs) (Nat.prod_primeFactors_dvd n))
    _ ≤ _ := hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Y_tuple_bound (w : E396Window) (u M X D : ℕ) (P : Finset ℕ)
    (hh : 0 < lowDigitHarm X (e396_B X))
    (hprod : ∀ q ∈ e396_tuples M P, 0 < ∏ i, q i ∧ (∏ i, q i) ≤ X)
    (hgood : ∀ n ∈ Ico X (e396_B X), ∀ q ∈ e396_tuples M P,
      (∏ i, q i) ∣ n → e396_SmoothAt u X n)
    (hcount : ∀ n ∈ Ico X (e396_B X), (P.filter (fun p => p ∣ n)).card ≤ D) :
    (1/4:ℝ) * (∑ p ∈ P, (p:ℝ)⁻¹)^M ≤
      (D:ℝ)^M * lowDigitRAvg X (e396_B X) (fun n => (w.Y u).val X n) := by
  classical
  rw [e396_tuple_recip, Finset.mul_sum]
  trans ∑ q ∈ e396_tuples M P,
    lowDigitRAvg X (e396_B X) (fun n => if (∏ i, q i) ∣ n then 1 else 0)
  · exact sum_le_sum fun q hq => e396_dvd_avg (hprod q hq).1 (hprod q hq).2 hh
  simp only [lowDigitRAvg]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_le_sum ?_
  intro n hn
  rw [← Finset.mul_sum, mul_left_comm ((D:ℝ)^M)]
  refine mul_le_mul_of_nonneg_left ?_ (lowDigitWeightAB_nonneg _ _ _)
  by_cases h : e396_SmoothAt u X n
  · have hy : (w.Y u).val X n = 1 := by simp [E396Window.Y,h]
    rw [hy,mul_one]
    exact (e396_tuple_count M n P).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcount n hn) M)
  · have he (q : Fin M → ℕ) (hq : q ∈ e396_tuples M P) : ¬ (∏ i, q i) ∣ n :=
      fun hd => h (hgood n hn q hq hd)
    rw [Finset.sum_eq_zero (fun q hq => ite_eq_right (he q hq))]
    exact mul_nonneg (by positivity) ((w.Y_unit u).1 X n)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_Y_primes (M t : ℕ) := (Ico (t^M) (t^(M+1))).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Y_slot {M t : ℕ} (q : Fin M → ℕ)
    (hq : q ∈ e396_tuples M (e396_Y_primes M t)) (i : Fin M) :
    (q i).Prime ∧ t^M ≤ q i ∧ q i < t^(M+1) := by
  obtain ⟨hl,hu⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hq i)
  exact ⟨hu,mem_Ico.mp hl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Y_size {M t : ℕ} (q : Fin M → ℕ)
    (hq : q ∈ e396_tuples M (e396_Y_primes M t)) :
    t^(M*M) ≤ (∏ i, q i) ∧ (∏ i, q i) ≤ t^(M*(M+1)) := by
  constructor
  · have hh : (∏ _i : Fin M, t^M) ≤ ∏ i, q i :=
      Finset.prod_le_prod (fun i _ => (e396_Y_slot q hq i).2.1)
    simpa only [prod_const,card_univ,Fintype.card_fin,pow_mul] using hh
  · have hh : (∏ i, q i) ≤ ∏ _i : Fin M, t^(M+1) :=
      Finset.prod_le_prod (fun i _ => (e396_Y_slot q hq i).2.2.le)
    rw [mul_comm M (M+1),pow_mul]
    simpa only [prod_const,card_univ,Fintype.card_fin] using hh

                                                             
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Y_forced {M u X t n : ℕ} (ht : 1 < t) (hM : 4*(u+1) ≤ M)
    (hx : t^(M*(M+1)) ≤ X) (hn : 0 < n) (hu : n ≤ t^((M+1)*(M+2)))
    (q : Fin M → ℕ) (hq : q ∈ e396_tuples M (e396_Y_primes M t))
    (hd : (∏ i, q i) ∣ n) : e396_SmoothAt u X n := by
  obtain ⟨m,rfl⟩ := hd
  have hm : m ≤ t^(3*M+2) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^(M*M))
    rw [← pow_add,show M*M+(3*M+2) = (M+1)*(M+2) by ring]
    exact (Nat.mul_le_mul_right _ (e396_Y_size q hq).1).trans hu
  intro p hp
  obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp hp
  have hp' : p ≤ t^(3*M+2) := by
    rcases hp.dvd_mul.mp hdp with he | he
    · obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff q).mp he
      have hh := e396_Y_slot q hq i
      exact ((Nat.le_of_dvd hh.1.pos hi).trans hh.2.2.le).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    · have hpos : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
      exact (Nat.le_of_dvd hpos he).trans hm
  refine (Nat.pow_le_pow_left hp' u).trans (le_trans ?_ hx)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.Y_window (w : E396Window) {u M t X : ℕ} (ht : 1 < t) (hM : 4*(u+1) ≤ M)
    (hx : t^(M*(M+1)) ≤ X) (hu : e396_B X ≤ t^((M+1)*(M+2)))
    (hh : 0 < lowDigitHarm X (e396_B X)) :
    (1/4:ℝ) * (e396_band_mass (t^M) (t^(M+1)))^M ≤
      (((M+1)*(M+2):ℕ):ℝ)^M * lowDigitRAvg X (e396_B X) (fun n => (w.Y u).val X n) := by
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  refine w.Y_tuple_bound u M X ((M+1)*(M+2)) (e396_Y_primes M t) hh ?_ ?_ ?_
  · intro q hq
    have hh := e396_Y_size q hq
    exact ⟨lt_of_lt_of_le (by positivity) hh.1, hh.2.trans hx⟩
  · intro n hn
    obtain ⟨hl,hu'⟩ := mem_Ico.mp hn
    exact e396_Y_forced ht hM hx (hx0.trans_le hl) (hu'.le.trans hu)
  · intro n hn
    obtain ⟨hl,hu'⟩ := mem_Ico.mp hn
    refine e396_count_large_primes ht (hx0.trans_le hl) (hu'.le.trans hu) _ ?_
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact ⟨hp,(Nat.le_self_pow (by omega : M ≠ 0) t).trans (mem_Ico.mp h).1⟩


                                                                      
                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Y_mass {M j : ℕ} (hM : 0 < M) (hj : 0 < j)
    (htheta : ∀ n : ℕ, j ≤ n → (n:ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta n) :
    1/(32*(M:ℝ)) ≤ e396_band_mass ((16^j)^M) ((16^j)^(M+1)) := by
  let t := 16^j
  have ht : 1 < t := Nat.one_lt_pow hj.ne' (by decide)
  have htM := Nat.le_self_pow hM.ne' t
  have hjt : j ≤ t := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) j)
  have h := e396_band_chunks (Nat.one_lt_pow hM.ne' ht)
    (fun n hn => htheta n (hjt.trans (htM.trans hn))) j htM
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow,Nat.cast_ofNat]
  dsimp only [t] at h
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_ofNat,hl,← pow_succ'] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ) * Real.log 2)
  rw [mul_one]
  exact h.trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Y_scale {M : ℕ} (hM : 0 < M) :
    ∀ᶠ X in atTop, ∃ t : ℕ, 1 < t ∧ t^(M*(M+1)) ≤ X ∧
      e396_B X ≤ t^((M+1)*(M+2)) ∧ 1/(32*(M:ℝ)) ≤ e396_band_mass (t^M) (t^(M+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 e396_theta_lower
  let D := M*(M+1)
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop (16^((N+D)*D) : ℕ), e396_B_factor_pow_le 1 (M+1),
    eventually_gt_atTop 0] with X hX hh hX0
  let j := Nat.log 16 X / D
  let t := 16^j
  have hj' : N+D ≤ j := (Nat.le_div_iff_mul_le hd).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < (16:ℕ)) hX)
  have hj : 0 < j := by omega
  have ht : 1 < t := Nat.one_lt_pow hj.ne' (by decide)
  have hl : t^D ≤ X := by
    rw [show t = 16^j from rfl,← pow_mul]
    exact Nat.pow_le_of_le_log hX0.ne' (Nat.div_mul_le_self _ _)
  have hu : X ≤ t^((M+1)*(M+1)) := by
    rw [show t = 16^j from rfl,← pow_mul]
    apply Nat.le_of_lt
    apply Nat.lt_pow_of_log_lt (by decide)
    have hlt : Nat.log 16 X < j*D+D := Nat.lt_div_mul_add hd
    refine hlt.trans_le ?_
    calc
      _ ≤ j*D+j := Nat.add_le_add_left (by omega) _
      _ = j*(D+1) := by ring
      _ ≤ j*((M+1)*(M+1)) := Nat.mul_le_mul_left _ (by unfold D; nlinarith)
  have hv : 2 ^ Nat.sqrt (Nat.log 2 X) ≤ t^(M+1) := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero M) (Nat.zero_le _)
    rw [← pow_mul t]
    rw [one_mul] at hh
    exact hh.trans hu
  refine ⟨t,ht,hl,?_,e396_Y_mass hM hj (fun n hn => hN n (by omega))⟩
  rw [show (M+1)*(M+2) = (M+1)*(M+1)+(M+1) by ring,pow_add]
  exact Nat.mul_le_mul hu hv


                                                                   
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.Y_lower {w : E396Window} (hw : w.harmonic e396_B)
    (u : ℕ) {M : ℕ} (hM : 4*(u+1) ≤ M) :
    (1/4:ℝ)*(1/(32*(M:ℝ)))^M ≤ (((M+1)*(M+2):ℕ):ℝ)^M * w.E (w.Y u) := by
  have ht := (hw.limit (w.Y u)).const_mul ((((M+1)*(M+2):ℕ):ℝ)^M)
  refine ge_of_tendsto ht ?_
  have hM0 : 0 < M := by omega
  filter_upwards [w.cofinal (e396_Y_scale hM0),w.cofinal e396_B_long.pos] with X hX hh
  obtain ⟨t,ht,hx,hu,hp⟩ := hX
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp M)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans (w.Y_window ht hM hx hu hh)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.Y_pos {w : E396Window} (hw : w.harmonic e396_B)
    (u : ℕ) : 0 < w.E (w.Y u) := by
  have h := hw.Y_lower u (M:=4*(u+1)) le_rfl
  by_contra! hle
  exact (lt_of_lt_of_le (by positivity) h).not_ge (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) hle)
end

                  
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridM (J d X : ℕ) := e396_geoT J d X ^ 4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridM_bound (J d X : ℕ) :
    e396_gridM J d X ≤ e396_L (10^J) X := by
  refine le_trans (Nat.pow_le_pow_right (e396_geoT_pos _ _ _) ?_)
    (e396_geoT_pow_le J d X)
  have := Nat.two_pow_pos d
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridM_div (w : E396Window) (J d i : ℕ) :
    Tendsto (fun X => e396_Hi J d i X / e396_gridM J d X) w.base atTop := by
  refine tendsto_atTop_mono' _ ?_ ((e396_tendsto_geoT J d).mono_left w.cofinal)
  refine Eventually.of_forall fun X => (Nat.le_div_iff_mul_le
    (pow_pos (e396_geoT_pos J d X) 4)).mpr ?_
  rw [← pow_succ']
  refine le_trans (Nat.pow_le_pow_right (e396_geoT_pos _ _ _) ?_)
    ((e396_geoT_pow_le J d X).trans (e396_L_le_Hi J d i X))
  have := Nat.two_pow_pos d
  omega

variable {w : E396Window} {J u d : ℕ} {μ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.grid_scale (hw : w.harmonic e396_B)
    (J d i : ℕ) [NeZero d] :
    w.blockStep e396_B d (e396_Hi J d (i+1)) (e396_Hi J d i)
      (e396_gridM J d) (e396_A J d) := by
  have hpow : ∀ᶠ X in w.base, ∀ p ∈ e396_A J d X, p^(10*2^d) ≤ e396_Hi J d (i+1) X :=
    Eventually.of_forall fun _ _ hp => e396_A_pow_le_Hi _ hp
  refine ⟨hw,e396_B_long,e396_A_band w J d,e396_A_array_pos hw e396_B_long J d,?_,?_,
    hpow,w.cofinal (e396_Hi_four_le _ _ _), (e396_tendsto_Hi _ _ _).mono_left w.cofinal,
    Eventually.of_forall (e396_Hi_mono _ _ _),e396_Hi_step_small _ _ _ _,?_⟩
  · refine squeeze_zero' ?_ ?_ (e396_A_size w)
    · exact Eventually.of_forall fun X => div_nonneg
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (lowDigitHarm_nonneg _ _)
    filter_upwards [w.cofinal (e396_L_le_log (by positivity : 0 < 10^J))] with X hx
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (add_le_add_left
        (Nat.cast_le.mpr ((e396_gridM_bound J d X).trans hx)) _)) (lowDigitHarm_nonneg _ _)
  · refine Eventually.of_forall fun X p hp => ?_
    simpa only [e396_gridM,← pow_mul] using (e396_A_mem hp).2.2.le
  intro z hz b hb A ε hε
  exact (e396_A_band w J d).grid_cube_error ⟨1/64,by norm_num,e396_A_mass w J d⟩ hpow
    (Eventually.of_forall fun _ _ hp => e396_Hi_step _ hp) hz hb A hε


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.fits_of_super [NeZero d] [Nontrivial (Fin d)]
    (hw : w.harmonic e396_B) (h : w.superFlat u d μ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (J : ℕ) :
    hw.fits u d J μ := by
  let T := e396_Hi J d
  let hp := e396_A_band w J d
  let s (i : ℕ) := hw.grid_scale J d i
  have hP := e396_A_array_pos hw e396_B_long J d
  obtain ⟨G,hG,hweak,hmem,hst⟩ :=
    hp.stationary_nu hw e396_B_long hP (s 0).size (s 0).top d u T
      (e396_gridM_div w J d) (fun i => (s i).nest) (fun i => (s i).off_diag)
  have he := h.transfer hw e396_B_long hp hP (e396_A_size w) (e396_A_le_log w J d)
    (s 0).growth (w.cofinal (e396_Hi_le_log_pow J d 0)) hweak
  have he' := E396Window.fejer_constant hw e396_B_long T s
    (fun i => w.cofinal (e396_Hi_four_le J d i))
    (fun k => by
      obtain ⟨i,hi⟩ := e396_Hi_cofinal J d k
      exact ⟨i,w.cofinal hi⟩)
    hμ hG.2 hmem hst he
  intro z hz _ ε hε
  have hn : ∀ᶠ n in w.base, ∀ j, |w.E (w.nuAvg (hp.nu hw e396_B_long) n *
      (w.Y u * z j)) - μ * w.E (z j)| ≤ ε := by
    refine eventually_all.mpr fun j => ?_
    have hj : z j ∈ w.tests d (fun L => L=T 0) := by
      unfold T
      rw [e396_Hi_zero]
      exact hz j
    have hu := Metric.tendsto_nhds.mp (hweak (z j) hj) ε hε
    filter_upwards [hu] with n hu'
    rw [Real.dist_eq,he' _ hj,mul_comm (w.Y u),mul_assoc] at hu'
    exact hu'.le
  obtain ⟨n,hn'⟩ := hn.exists
  refine ⟨_,hp.nuAvg_weight hw e396_B_long hP n (e396_reserved J)
    (fun j => Eventually.of_forall (e396_A_disjoint_pool d j)) 1 ?_,hn'⟩
  simp only [pow_one]
  exact e396_A_le_log w J d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_super_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀, ∀ (w : E396Window), w.harmonic e396_B →
    w.superFlat u (2^d+2) (w.E (w.Y u))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_super (hc : e396_super_input) : carryInput := by
  apply carryInput_of_finite
  intro d hd u₀
  obtain ⟨u,hu,h⟩ := hc d hd u₀
  refine ⟨u,hu,fun w hw => ?_⟩
  have hμ := hw.Y_pos u
  have hu' := (w.E_mono (w.Y_unit u).2).trans_eq w.E_one
  exact ⟨_,hμ,fun n => ⟨n+1,n.lt_succ_self,hw.fits_of_super (h w hw) ⟨hμ.le,hu'⟩ _⟩⟩
end

                
section
open Filter Finset Topology

                                                                     
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_super_exp (k i : ℕ) : ℕ := (k+1) * (2 ^ (64*(k+1)^2)) ^ i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_super_primes (k i X : ℕ) : Finset ℕ :=
  (Ico ((Nat.log 2 X) ^ e396_super_exp k i)
    ((Nat.log 2 X) ^ e396_super_exp k (i+1))).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_super_exp_pos (k i : ℕ) : 0 < e396_super_exp k i := by
  unfold e396_super_exp
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_super_exp_step (k i : ℕ) :
    e396_super_exp k (i+1) = e396_super_exp k i * 2 ^ (64*(k+1)^2) := by
  rw [e396_super_exp,e396_super_exp,pow_succ,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_super_cut_mono (k X : ℕ) :
    Monotone (fun i => (Nat.log 2 X) ^ e396_super_exp k i) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [e396_super_exp_step,pow_mul]
  exact Nat.le_self_pow (by positivity) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_super_primes_mem {k i X p : ℕ} (hp : p ∈ e396_super_primes k i X) :
    p.Prime ∧ (Nat.log 2 X) ^ e396_super_exp k i ≤ p ∧
      p < (Nat.log 2 X) ^ e396_super_exp k (i+1) :=
  ⟨(mem_filter.mp hp).2, mem_Ico.mp (mem_filter.mp hp).1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_super_primes_disjoint (k : ℕ) {i j : ℕ} (hij : i < j) (X : ℕ) :
    Disjoint (e396_super_primes k i X) (e396_super_primes k j X) := by
  refine disjoint_left.mpr fun p hi hj => ?_
  exact (e396_super_primes_mem hi).2.2.not_ge
    ((e396_super_cut_mono k X hij).trans (e396_super_primes_mem hj).2.1)

                                                                          
                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_super_primes_mass (k : ℕ) :
    ∀ᶠ X in atTop, ∀ i : ℕ, ((k:ℝ)+1)^2 ≤ e396_pmass (e396_super_primes k i) X ∧
      e396_pmass (e396_super_primes k i) X ≤ 256 * ((k:ℝ)+1)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 e396_band_square_chain
  filter_upwards [e396_tendsto_log.eventually_ge_atTop N] with X hX
  intro i
  have hh := hN ((Nat.log 2 X)^e396_super_exp k i)
    (hX.trans (Nat.le_self_pow (e396_super_exp_pos k i).ne' _)) (64*(k+1)^2)
  push_cast at hh
  have he : e396_pmass (e396_super_primes k i) X =
      e396_band_mass ((Nat.log 2 X)^e396_super_exp k i)
        (((Nat.log 2 X)^e396_super_exp k i) ^ (2 ^ (64*(k+1)^2))) := by
    rw [← pow_mul, ← e396_super_exp_step]
    rfl
  rw [he]
  constructor <;> linarith only [hh.1, hh.2]

                                                                
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.SuperBand (w : E396Window) (T : ℕ → ℕ) (k a : ℕ)
    (P : ℕ → Finset ℕ) : Prop where
  band : w.PrimeBand P
  low : ∀ᶠ X in w.base, ∀ p ∈ P X, (Nat.log 2 X)^(k+1) ≤ p
  powers : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(k+4) ≤ T X
  top : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ (Nat.log 2 X)^a
  size : Tendsto (fun X => Real.log ((((Nat.log 2 X)^a : ℕ):ℝ)+1) /
    lowDigitHarm X (e396_B X)) w.base (𝓝 0)
  mass : ∀ᶠ X in w.base, ((k:ℝ)+1)^2 ≤ e396_pmass P X

variable {w : E396Window} {T : ℕ → ℕ} {k a : ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperBand.four (hP : w.SuperBand T k a P) :
    ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ T X := by
  filter_upwards [hP.band.prime,hP.powers] with X hp hX
  exact fun p h => (Nat.pow_le_pow_right (hp _ h).pos (Nat.le_add_left 4 k)).trans (hX _ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperBand.array_lower (hP : w.SuperBand T k a P)
    {B : ℕ → ℕ} (hw : w.harmonic B) (h : lowDigitLong id B) :
    ((k:ℝ)+1)^2 ≤ w.E (hP.band.array hw h) :=
  ge_of_tendsto (hP.band.mass_tendsto hw h) hP.mass

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperBand.array_pos (hP : w.SuperBand T k a P)
    {B : ℕ → ℕ} (hw : w.harmonic B) (h : lowDigitLong id B) :
    0 < w.E (hP.band.array hw h) :=
  lt_of_lt_of_le (by positivity) (hP.array_lower hw h)

                                                                      
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.select_band (hT : w.superScale T) (k n : ℕ)
    (s : ℕ → Fin n) : w.SuperBand T k (e396_super_exp k n)
      (fun X => e396_super_primes k (s X) X) := by
  let Q (X : ℕ) := e396_super_primes k (s X) X
  let a := e396_super_exp k n
  have hl (X : ℕ) (p : ℕ) (hp : p ∈ Q X) : (Nat.log 2 X)^(k+1) ≤ p := by
    have hu := (e396_super_cut_mono k X (Nat.zero_le (s X).val)).trans (e396_super_primes_mem hp).2.1
    simpa only [e396_super_exp,pow_zero,mul_one] using hu
  have hu (X : ℕ) (p : ℕ) (hp : p ∈ Q X) : p ≤ (Nat.log 2 X)^a :=
    (e396_super_primes_mem hp).2.2.le.trans (e396_super_cut_mono k X (s X).isLt)
  have hm := w.cofinal (e396_super_primes_mass k)
  refine ⟨⟨?_,?_,?_,256*((k:ℝ)+1)^2,?_⟩, Eventually.of_forall hl, ?_, Eventually.of_forall hu,
    (e396_log_pow_div_harm a).mono_left w.cofinal, ?_⟩
  · exact Eventually.of_forall fun _ _ hp => (e396_super_primes_mem hp).1
  · intro H
    filter_upwards [w.cofinal (e396_tendsto_log.eventually_gt_atTop H)] with X hX
    intro p hp
    exact hX.trans_le ((Nat.le_self_pow (Nat.succ_ne_zero k) _).trans (hl X p hp))
  · intro r
    filter_upwards [w.cofinal (e396_log_pow_le 1 (a*r))] with X hX
    rw [one_mul, pow_mul] at hX
    exact fun p hp => (Nat.pow_le_pow_left (hu X p hp) _).trans hX
  · filter_upwards [hm] with X hX
    exact (hX (s X)).2
  · filter_upwards [hT.1 (a*(k+4))] with X hX
    rw [pow_mul] at hX
    exact fun p hp => (Nat.pow_le_pow_left (hu X p hp) _).trans hX
  · filter_upwards [hm] with X hX
    exact (hX (s X)).1

                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.prime_band (hT : w.superScale T) (k : ℕ) :
    ∃ (P : ℕ → Finset ℕ) (a : ℕ), w.SuperBand T k a P :=
  ⟨_,_,hT.select_band k 1 (fun _ => 0)⟩

                                                                      
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.prime_bands (hT : w.superScale T) (k n : ℕ) :
    ∃ (Q : Fin n → ℕ → Finset ℕ) (a : ℕ),
      (∀ i j : Fin n, i ≠ j → ∀ X, Disjoint (Q i X) (Q j X)) ∧
      (∀ i, w.SuperBand T k a (Q i)) ∧
      ∀ s : ℕ → Fin n, w.SuperBand T k a (fun X => Q (s X) X) := by
  refine ⟨fun i => e396_super_primes k i,e396_super_exp k n,?_,
    fun i => hT.select_band k n (fun _ => i), hT.select_band k n⟩
  intro i j hij X
  rcases lt_or_gt_of_ne hij with h|h
  · exact e396_super_primes_disjoint k (show i.val < j.val from h) X
  · exact (e396_super_primes_disjoint k (show j.val < i.val from h) X).symm


                                                                      
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperBand.pick (hP : w.SuperBand T k a P)
    {B : ℕ → ℕ} (hw : w.harmonic B) (h : lowDigitLong id B)
    (F : ℕ → ℕ → ℝ)
    (hF : ∀ᶠ X in w.base, (∑ p ∈ P X, (p:ℝ)⁻¹ * F X p) ≤
      3 * Real.sqrt (w.E (hP.band.array hw h))) :
    ∀ᶠ X in w.base, ∃ p ∈ P X, p.Prime ∧ (Nat.log 2 X)^(k+1) ≤ p ∧
      p^(k+4) ≤ T X ∧ p ≤ (Nat.log 2 X)^a ∧ F X p < 8 / ((k:ℝ)+1) := by
  let μ := w.E (hP.band.array hw h)
  have hμ : 0 < μ := hP.array_pos hw h
  have hs : (k:ℝ)+1 ≤ Real.sqrt μ :=
    (Real.le_sqrt (by positivity) hμ.le).mpr (hP.array_lower hw h)
  have ht := (hP.band.mass_tendsto hw h).eventually (lt_mem_nhds (half_lt_self hμ))
  filter_upwards [hP.band.prime,hP.low,hP.powers,hP.top,ht,hF] with X hp hl hu hm he hX
  have he' : μ/2 < e396_pmass P X := he
  by_contra! hbad
  have hlower : 8 / ((k:ℝ)+1) * e396_pmass P X ≤ 3 * Real.sqrt μ := by
    refine le_trans ?_ hX
    rw [e396_pmass, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hpx => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hbad p hpx (hp p hpx) (hl p hpx) (hu p hpx) (hm p hpx)) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlower
  have hh := hlower.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_assoc, ← sq, Real.sq_sqrt hμ.le] at hh
  linarith only [hh,he',hμ]
end

                     
section
open Filter Topology Finset

variable {w : E396Window} {d u : ℕ} {F : w.A} {H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.min {L : ℕ → ℕ} (hH : w.superScale H) (hL : w.superScale L) :
    w.superScale (fun X => min (H X) (L X)) := by
  refine ⟨fun k => ?_,hH.2.mono fun X hX => (Nat.pow_le_pow_left (min_le_left _ _) 4).trans hX⟩
  exact ((hH.1 k).and (hL.1 k)).mono fun _ hX => le_min hX.1 hX.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.duals_super [Nontrivial (Fin d)]
    (hw : w.harmonic e396_B) (hH : w.superScale H)
    (hF : F ∈ w.duals d w.superScale) :
    ∃ T : ℕ → ℕ, w.superScale T ∧ ∀ L : ℕ → ℕ, Tendsto L w.base atTop →
      (∀ᶠ X in w.base, L X ≤ T X) → F ∈ w.tests d (fun a => a=L) := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s,T,g,hT,hg,he⟩ := hx
    refine ⟨T,hT,fun L hL hle => hw.tests_nest e396_B_long d T L hL hle ?_
      (E396Window.Dual.test ⟨s,T,g,rfl,hg,he⟩)⟩
    exact hT.2.mono fun _ hX => (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hX
  | algebraMap r => exact ⟨H,hH,fun _ _ _ => Subalgebra.algebraMap_mem _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨T,ht,hx'⟩ := hx
    obtain ⟨V,hv,hy'⟩ := hy
    refine ⟨_,ht.min hv,fun L hL hle => Subalgebra.add_mem _ (hx' L hL ?_) (hy' L hL ?_)⟩
    · exact hle.mono fun _ hX => (le_min_iff.mp hX).1
    · exact hle.mono fun _ hX => (le_min_iff.mp hX).2
  | mul x y _ _ hx hy =>
    obtain ⟨T,ht,hx'⟩ := hx
    obtain ⟨V,hv,hy'⟩ := hy
    refine ⟨_,ht.min hv,fun L hL hle => Subalgebra.mul_mem _ (hx' L hL ?_) (hy' L hL ?_)⟩
    · exact hle.mono fun _ hX => (le_min_iff.mp hX).1
    · exact hle.mono fun _ hX => (le_min_iff.mp hX).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.slowScale (w : E396Window) (T : ℕ → ℕ) :=
  ∃ k : ℕ → ℕ, Tendsto k w.base atTop ∧
    (∀ X, T X = (Nat.log 2 X)^(k X+1)) ∧ ∀ᶠ X in w.base, (k X+1)^(k X+1) ≤ e396_H X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.super_diagonal (w : E396Window) (T : ℕ → ℕ → ℕ)
    (hT : ∀ i, w.superScale (T i)) :
    ∃ L : ℕ → ℕ, w.superScale L ∧ w.slowScale L ∧
      ∀ (i a : ℕ), ∀ᶠ X in w.base, (L X)^a ≤ T i X := by
  let R (n X : ℕ) := (n+1)^(n+1) ≤ e396_H X ∧
    ∀ i ∈ range (n+1), (Nat.log 2 X)^((n+1)*(n+1)) ≤ T i X
  have hr (n : ℕ) : ∀ᶠ X in w.base, R n X :=
    Eventually.and (w.cofinal (e396_tendsto_H.eventually_ge_atTop _))
      ((eventually_all_finset _).mpr fun i _ => (hT i).1 _)
  obtain ⟨k,hk,hkr⟩ := w.diagonal R hr
  let L (X : ℕ) := (Nat.log 2 X)^(k X+1)
  have he := w.cofinal (e396_tendsto_log.eventually_gt_atTop 0)
  have hu (i a : ℕ) : ∀ᶠ X in w.base, (L X)^a ≤ T i X := by
    filter_upwards [hkr,he,hk.eventually_ge_atTop i,hk.eventually_ge_atTop a] with X hX hp hi ha
    unfold L
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ (Nat.le_succ_of_le ha))).trans
      (hX.2 i (mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine ⟨L,⟨fun a => ?_,?_⟩,⟨k,hk,fun _ => rfl,hkr.mono fun _ hX => hX.1⟩,hu⟩
  · filter_upwards [he,hk.eventually_ge_atTop a] with X hp ha
    exact Nat.pow_le_pow_right hp (Nat.le_succ_of_le ha)
  · filter_upwards [hu 0 4,(hT 0).2] with X h1 h2
    exact h1.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h2)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.super_concentrate [Nontrivial (Fin d)]
    (hw : w.harmonic e396_B) (hH : w.superScale H) (hF : F ∈ w.tests d w.superScale) :
    ∃ T : ℕ → ℕ, w.superScale T ∧ w.slowScale T ∧ ∀ a : ℕ, 0 < a →
      F ∈ w.tests d (fun L => L = (fun X => T X^a)) := by
  choose z hz hb using fun i : ℕ => hF.2 (1/((i:ℝ)+1)) (by positivity)
  choose V hv hzv using fun i => hw.duals_super hH (hz i)
  obtain ⟨T,hT,hslow,ht⟩ := w.super_diagonal V hv
  refine ⟨T,hT,hslow,fun a ha => ?_⟩
  apply w.test_closed _ (w.duals_bdd d _) F hF.1
  intro ε hε
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
  have htend : Tendsto (fun X => T X^a) w.base atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow ha.ne' _) hT.tendsto
  exact ⟨z i,hzv i _ htend (ht i a),(hb i).trans hi⟩

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.SuperProjection (w : E396Window) (d u : ℕ) (T : ℕ → ℕ) (F : w.A) : Prop where
  scale : w.superScale T
  slow : w.slowScale T
  unit : 0 ≤ F ∧ F ≤ 1
  local_mem : ∀ a : ℕ, 0 < a → F ∈ w.tests d (fun L => L = (fun X => T X^a))
  orth : ∀ z ∈ w.tests d w.superScale, w.E ((w.Y u-F)*z) = 0
  positive : 0 < w.E ((w.Y u-w.E (w.Y u) • (1:w.A))*F)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.mem (hf : w.SuperProjection d u H F) :
    F ∈ w.tests d (fun L => L=H) := by
  simpa only [pow_one] using hf.local_mem 1 (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.super_obstruction [Nontrivial (Fin d)]
    (hw : w.harmonic e396_B) (hf : ¬ w.superFlat u d (w.E (w.Y u))) :
    ∃ T : ℕ → ℕ, ∃ F : w.A, w.SuperProjection d u T F := by
  unfold superFlat at hf
  push Not at hf
  obtain ⟨H,hH,z,hz,hne⟩ := hf
  obtain ⟨F,hF,ho⟩ := w.test_project _ (w.duals_bdd d w.superScale) (w.Y u) 1
    (w.Y_unit u).1 (w.Y_unit u).2 (by simp)
  have ho' : ∀ v ∈ w.tests d w.superScale, w.E ((w.Y u-F)*v) = 0 := ho
  obtain ⟨T,hT,hslow,hmem⟩ := hw.super_concentrate hH (d:=d) (F:=F) hF.1
  refine ⟨T,F,hT,hslow,hF.2,hmem,ho',?_⟩
  have hz' : z ∈ w.tests d w.superScale :=
    w.tests_mono le_rfl (fun L e => by subst L; exact hH) hz
  let μ := w.E (w.Y u)
  let c := μ • (1:w.A)
  have hdiff (v : w.A) (hv : v ∈ w.tests d w.superScale) :
      w.E ((w.Y u-c)*v) = w.E ((F-c)*v) := by
    rw [show (w.Y u-c)*v = (w.Y u-F)*v + (F-c)*v by ring,map_add,ho' v hv,zero_add]
  have hc : w.E ((w.Y u-c)*c) = 0 := by
    unfold c μ
    rw [mul_smul_comm,mul_one,map_smul,map_sub,map_smul,w.E_one]
    simp
  have hv : w.E ((w.Y u-c)*F) = w.E ((F-c)^2) := by
    rw [hdiff F hF.1,sq,mul_sub,map_sub,← hdiff c ((w.tests d _).smul_mem (w.tests d _).one_mem μ),
      hc,sub_zero]
  rw [hv]
  by_contra! h
  have hzero := h.antisymm (w.E_sq _)
  have hs := w.E_cs (F-c) z
  rw [hzero,zero_mul,← hdiff z hz'] at hs
  exact hne (sq_eq_zero_iff.mp (hs.antisymm (Erdos389Aux.rootSqNonnegative _)))
end

            
section
open Filter Finset Topology

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_narrow_bin (N p : ℕ) : ℕ × ℕ :=
  (Nat.log 2 p, p * N^4 / 2 ^ Nat.log 2 p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_narrow_bin_mem {N p : ℕ} (hN : 2 ≤ N) (hp : Nat.log 2 p ≤ N) :
    e396_narrow_bin N p ∈ range (N+1) ×ˢ range (2*N^4) := by
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp), mem_range.mpr ?_⟩
  change p * N^4 / 2 ^ Nat.log 2 p < 2*N^4
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hn : 0 < N := by omega
  rw [pow_succ] at hu
  exact (Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < N^4)).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_narrow_bin_close {N R p : ℕ} (hR : 0 < R)
    (he : e396_narrow_bin N p = e396_narrow_bin N R) :
    p * N^4 ≤ R * (N^4+1) := by
  obtain ⟨hlog,hdiv⟩ := Prod.mk.inj he
  rw [hlog] at hdiv
  have ht := Nat.lt_div_mul_add (a := p * N^4) (by positivity : 0 < 2 ^ Nat.log 2 R)
  rw [hdiv] at ht
  rw [Nat.mul_add, Nat.mul_one]
  exact ht.le.trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.pow_log_le_self _ hR.ne'))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_narrow_bin_count {N : ℕ} (hN : 2 ≤ N) :
    4 * (range (N+1) ×ˢ range (2*N^4)).card < N^10 := by
  rw [card_product, card_range, card_range]
  have h : 16 < N^5 := lt_of_lt_of_le (by decide : 16 < 2^5) (Nat.pow_le_pow_left hN 5)
  have hn : 0 < N := by omega
  calc
    _ ≤ 4 * (2*N * (2*N^4)) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
    _ = 16 * N^5 := by ring
    _ < N^5 * N^5 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = N^10 := (pow_add _ 5 5).symm

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_narrow_bin_mass {S : Finset ℕ} {N : ℕ} (hN : 2 ≤ N)
    (hs : ∀ p ∈ S, Nat.log 2 p ≤ N)
    (hm : 1/4 ≤ ∑ p ∈ S, (p:ℝ)⁻¹) :
    ∃ b : ℕ × ℕ, 1 < (∑ p ∈ S.filter (fun p => e396_narrow_bin N p = b), (p:ℝ)⁻¹)
        * (N:ℝ)^10 := by
  let J := range (N+1) ×ˢ range (2*N^4)
  have hmap (p : ℕ) (hp : p ∈ S) : e396_narrow_bin N p ∈ J := e396_narrow_bin_mem hN (hs p hp)
  have hc : 4 * (J.card:ℝ) < (N:ℝ)^10 := by exact_mod_cast e396_narrow_bin_count hN
  by_contra! h
  have hu := sum_le_card_nsmul J _ 1 (fun b _ => h b)
  rw [← sum_mul, sum_fiberwise_of_maps_to hmap, nsmul_eq_mul, mul_one] at hu
  linarith only [hc, hu, mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ (N:ℝ)^10)]

                                                                     
                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_narrow_finite {S : Finset ℕ} {N : ℕ} (hN : 2 ≤ N)
    (hpos : ∀ p ∈ S, 0 < p) (hs : ∀ p ∈ S, Nat.log 2 p ≤ N)
    (hm : 1/4 ≤ ∑ p ∈ S, (p:ℝ)⁻¹) :
    ∃ (R : ℕ) (Q : Finset ℕ), R ∈ Q ∧ Q ⊆ S ∧
      (∀ p ∈ Q, R ≤ p ∧ p*N^4 ≤ R*(N^4+1)) ∧ R ≤ Q.card*N^10 := by
  obtain ⟨b,hb⟩ := e396_narrow_bin_mass hN hs hm
  let Q := S.filter fun p => e396_narrow_bin N p = b
  change 1 < (∑ p ∈ Q, (p:ℝ)⁻¹) * (N:ℝ)^10 at hb
  have hQ : Q.Nonempty := by
    by_contra h
    norm_num [not_nonempty_iff_eq_empty.mp h] at hb
  let R := Q.min' hQ
  have hr : R ∈ Q := min'_mem _ _
  have sub : Q ⊆ S := filter_subset _ _
  have hR := hpos R (sub hr)
  have hmin (p : ℕ) (hp : p ∈ Q) : R ≤ p := min'_le _ _ hp
  refine ⟨R,Q,hr,sub,?_,?_⟩
  · intro p hp
    exact ⟨hmin p hp,e396_narrow_bin_close hR
      ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)⟩
  · have hu : (∑ p ∈ Q, (p:ℝ)⁻¹) ≤ (Q.card:ℝ)/R := by
      rw [div_eq_mul_inv, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun p hp =>
        inv_anti₀ (by exact_mod_cast hR) (by exact_mod_cast hmin p hp))
    have hh := hb.le.trans (mul_le_mul_of_nonneg_right hu (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul] at hh
    exact_mod_cast hh

                                                                          
                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_narrow_good_mass (S : Finset ℕ) (F : ℕ → ℝ) {m μ : ℝ} (hm : 1 ≤ m)
    (hμ : m^2 ≤ μ) (hs : μ/2 ≤ ∑ p ∈ S, (p:ℝ)⁻¹)
    (hn : ∀ p ∈ S, 0 ≤ F p)
    (hc : (∑ p ∈ S, (p:ℝ)⁻¹ * F p) ≤ 3 * Real.sqrt μ) :
    1/4 ≤ ∑ p ∈ S.filter (fun p => F p ≤ 16/m), (p:ℝ)⁻¹ := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hμ1 : 1 ≤ μ := (one_le_pow₀ hm).trans hμ
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ1
  have hu : m * (∑ p ∈ S, (p:ℝ)⁻¹ * F p) ≤ 3*μ := by
    calc
      _ ≤ m * (3 * Real.sqrt μ) := mul_le_mul_of_nonneg_left hc hm0.le
      _ ≤ Real.sqrt μ * (3 * Real.sqrt μ) := mul_le_mul_of_nonneg_right
        ((Real.le_sqrt hm0.le hμ0).mpr hμ) (by positivity)
      _ = 3*μ := by rw [mul_left_comm, ← sq, Real.sq_sqrt hμ0]
  have hcost : 16 * (∑ p ∈ S, (p:ℝ)⁻¹) ≤
      16 * (∑ p ∈ S.filter (fun p => F p ≤ 16/m), (p:ℝ)⁻¹) +
        m * (∑ p ∈ S, (p:ℝ)⁻¹ * F p) := by
    simp only [sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    split
    · exact le_add_of_nonneg_right (mul_nonneg hm0.le (mul_nonneg (by positivity) (hn p hp)))
    · rename_i h
      rw [mul_zero,zero_add,mul_comm m,mul_assoc,mul_comm (16:ℝ)]
      exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hm0).mp (lt_of_not_ge h)).le (by positivity)
  linarith only [hcost,hs,hu,hμ1]

variable {w : E396Window} {T B : ℕ → ℕ} {k a : ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperBand.narrow (hP : w.SuperBand T k a P)
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (F : ℕ → ℕ → ℝ) (hn : ∀ X p, 0 ≤ F X p)
    (hF : ∀ᶠ X in w.base, (∑ p ∈ P X, (p:ℝ)⁻¹ * F X p) ≤
      3 * Real.sqrt (w.E (hP.band.array hw h))) :
    ∀ᶠ X in w.base, ∃ (R : ℕ) (Q : Finset ℕ), Q ⊆ P X ∧
      (Nat.log 2 X)^(k+1) ≤ R ∧ R^(k+4) ≤ T X ∧ R ≤ (Nat.log 2 X)^a ∧
      (∀ p ∈ Q, R ≤ p ∧ p*(Nat.log 2 X)^4 ≤ R*((Nat.log 2 X)^4+1) ∧
        F X p ≤ 16/((k:ℝ)+1)) ∧ R ≤ Q.card*(Nat.log 2 X)^10 := by
  have ht := (hP.band.mass_tendsto hw h).eventually
    (lt_mem_nhds (half_lt_self (hP.array_pos hw h)))
  filter_upwards [hP.band.prime,hP.low,hP.powers,hP.top,hP.band.small 1,
    w.cofinal (e396_tendsto_log.eventually_ge_atTop 2),ht,hF]
    with X hp hl hu hm hs hN he hX
  have hm1 : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hg := e396_narrow_good_mass (P X) (F X) hm1 (hP.array_lower hw h)
    he.le (fun p _ => hn X p) hX
  obtain ⟨R,Q,hr,hq,hb,hc⟩ := e396_narrow_finite hN
    (fun p hpx => (hp p (mem_filter.mp hpx).1).pos)
    (fun p hpx => Nat.log_mono_right (by simpa only [pow_one] using hs p (mem_filter.mp hpx).1)) hg
  have sub : Q ⊆ P X := hq.trans (filter_subset _ _)
  refine ⟨R,Q,sub,hl R (sub hr),hu R (sub hr),hm R (sub hr),?_,hc⟩
  intro p hpx
  exact ⟨(hb p hpx).1,(hb p hpx).2,(mem_filter.mp (hq hpx)).2⟩
end

                 
section
open Filter Topology Finset

variable {w : E396Window} {d u : ℕ} {F : w.A} {H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.dilationLoss (w : E396Window) (F : w.A) (X p : ℕ) :=
  w.avg X (fun n => (F.val X (p*n) - F.val X n)^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.dilationLoss_nonneg (w : E396Window) (F : w.A) (X p : ℕ) :
    0 ≤ w.dilationLoss F X p :=
  (map_zero (w.avg X)).ge.trans (w.mono X (fun _ => Erdos389Aux.rootSqNonnegative _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.StableBandAt (w : E396Window) (F : w.A) (H : ℕ → ℕ) (k X R : ℕ)
    (Q : Finset ℕ) : Prop where
  low : (Nat.log 2 X)^(k+1) ≤ R
  power : R^(k+4) ≤ H X
  prime : ∀ p ∈ Q, Nat.Prime p
  level : ∀ p ∈ Q, R ≤ p
  close : ∀ p ∈ Q, p*(Nat.log 2 X)^4 ≤ R*((Nat.log 2 X)^4+1)
  top : ∀ p ∈ Q, p^(k+4) ≤ H X
  cost : ∀ p ∈ Q, w.dilationLoss F X p ≤ 16/((k:ℝ)+1)
  many : R ≤ Q.card*(Nat.log 2 X)^10

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.stable_stage [Nontrivial (Fin d)]
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) (k : ℕ) :
    ∀ᶠ X in w.base, ∃ R : ℕ, ∃ Q : Finset ℕ, w.StableBandAt F H k X R Q := by
  obtain ⟨P,a,hP⟩ := hf.scale.prime_band k
  have ht := hP.band.super_stationary hw e396_B_long (hP.array_pos hw e396_B_long) hP.size
    hP.top hf.scale hP.four d u hf.unit hf.mem hf.orth
  have h := hP.narrow hw e396_B_long (w.dilationLoss F) (w.dilationLoss_nonneg F) ht
  filter_upwards [h,hP.band.prime,hP.powers] with X he hp hh
  obtain ⟨R,Q,hQ,h1,h2,_,h3,h4⟩ := he
  exact ⟨R,Q,h1,h2,fun p hq => hp p (hQ hq),fun p hq => (h3 p hq).1,fun p hq => (h3 p hq).2.1,
    fun p hq => hh p (hQ hq),fun p hq => (h3 p hq).2.2,h4⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.StableBand (w : E396Window) (F : w.A) (H R : ℕ → ℕ)
    (Q : ℕ → Finset ℕ) : Prop where
  good : ∃ k : ℕ → ℕ, Tendsto k w.base atTop ∧ ∀ᶠ X in w.base, w.StableBandAt F H (k X) X (R X) (Q X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.stable [Nontrivial (Fin d)]
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) :
    ∃ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ), w.StableBand F H R Q := by
  classical
  obtain ⟨k,hk,h⟩ := w.diagonal (fun k X => ∃ R Q, w.StableBandAt F H k X R Q)
    (hf.stable_stage hw)
  have he (X : ℕ) : ∃ R Q,
      (∃ i j, w.StableBandAt F H (k X) X i j) → w.StableBandAt F H (k X) X R Q := by
    by_cases hh : ∃ R Q, w.StableBandAt F H (k X) X R Q
    · obtain ⟨R,Q,hQ⟩ := hh
      exact ⟨R,Q,fun _ => hQ⟩
    exact ⟨0,∅,fun he => (hh he).elim⟩
  choose R Q hr using he
  exact ⟨R,Q,⟨k,hk,h.mono hr⟩⟩
end

              
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_roughSet (u X D : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, X < p^u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_roughCoeff (d : ℕ) : ℝ := (-1:ℝ)^d.primeFactors.card

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_roughApprox (u X D n : ℕ) : ℝ :=
  ∑ d ∈ e396_roughSet u X D, if d ∣ n then e396_roughCoeff d else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_large (u X n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => X < p^u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_mem {u X D d : ℕ} : d ∈ e396_roughSet u X D ↔
    1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, X < p^u := by
  classical
  rw [e396_roughSet,mem_filter,mem_Icc,and_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_roughCoeff_abs (d : ℕ) : |e396_roughCoeff d| = 1 := by
  rw [e396_roughCoeff,abs_pow,abs_neg,abs_one,one_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_mono {D Y : ℕ} (u X : ℕ) (h : D ≤ Y) :
    e396_roughSet u X D ⊆ e396_roughSet u X Y := by
  intro d hd
  obtain ⟨hl,hu,hs,hp⟩ := e396_rough_mem.mp hd
  exact e396_rough_mem.mpr ⟨hl,hu.trans h,hs,hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_inj (u X D : ℕ) :
    Set.InjOn Nat.primeFactors (↑(e396_roughSet u X D) : Set ℕ) := by
  intro d hd e he hh
  calc
    d = ∏ p ∈ d.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree (e396_rough_mem.mp hd).2.2.1).symm
    _ = ∏ p ∈ e.primeFactors, p := by rw [hh]
    _ = e := Nat.prod_primeFactors_of_squarefree (e396_rough_mem.mp he).2.2.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_squarefree_prod {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hpp := hp p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, q.Prime := fun q hq => hp _ (mem_insert_of_mem hq)
    rw [prod_insert h,Nat.squarefree_mul_iff]
    refine ⟨Nat.coprime_prod_right_iff.mpr ?_,hpp.squarefree,ih hs⟩
    exact fun q hq => (Nat.coprime_primes hpp (hs q hq)).mpr (by rintro rfl; contradiction)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_large_card (u X n : ℕ) (hX : 0 < X) (hn : 0 < n) (hnX : n ≤ X^2) :
    (e396_large u X n).card ≤ 2*u := by
  let S := e396_large u X n
  by_contra! h
  have hh : 2*u < S.card := h
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hsub : S ⊆ n.primeFactors := filter_subset _ _
  have hprod : ∏ q ∈ S, q ≤ X^2 := (Nat.le_of_dvd hn
    ((prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
      (Nat.prod_primeFactors_dvd n))).trans hnX
  have hstrict : (∏ _q ∈ S, X) < ∏ q ∈ S, q ^ u :=
    prod_lt_prod_of_nonempty₀ (fun _ _ => hX) (fun q hq => (mem_filter.mp hq).2) hS
  rw [prod_const,prod_pow] at hstrict
  apply hstrict.not_ge
  refine (Nat.pow_le_pow_left hprod _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hX hh.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_sub {u X D n d : ℕ} (hn : 0 < n)
    (hd : d ∈ e396_roughSet u X D) (hdn : d ∣ n) :
    d.primeFactors ⊆ e396_large u X n :=
  fun p hp => mem_filter.mpr ⟨Nat.primeFactors_mono hdn hn.ne' hp,
    (e396_rough_mem.mp hd).2.2.2 p hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_full {u X n D : ℕ} (hn : 0 < n) (hnD : n ≤ D)
    [Decidable (e396_SmoothAt u X n)] :
    e396_roughApprox u X D n = if e396_SmoothAt u X n then 1 else 0 := by
  let S := e396_large u X n
  have he : e396_roughApprox u X D n = ∏ _p ∈ S, (1+(-1:ℝ)) := by
    rw [e396_roughApprox,← sum_filter,prod_one_add]
    refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hdiv⟩ := mem_filter.mp hd
      exact mem_powerset.mpr (e396_rough_sub hn hd hdiv)
    · intro d hd e he hh
      exact e396_rough_inj u X D (mem_filter.mp hd).1 (mem_filter.mp he).1 hh
    · intro T hT
      have hsub : T ⊆ n.primeFactors := (mem_powerset.mp hT).trans (filter_subset _ _)
      have hp : ∀ p ∈ T, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hsub h)
      have hdiv := (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans
        (Nat.prod_primeFactors_dvd n)
      refine ⟨∏ p ∈ T, p,mem_filter.mpr ⟨e396_rough_mem.mpr ⟨prod_pos fun p h => (hp p h).pos,
        (Nat.le_of_dvd hn hdiv).trans hnD,e396_squarefree_prod hp,?_⟩,hdiv⟩,
        Nat.primeFactors_prod hp⟩
      rw [Nat.primeFactors_prod hp]
      exact fun _ h => (mem_filter.mp (mem_powerset.mp hT h)).2
    · intro d _
      rw [e396_roughCoeff,prod_const]
  rw [he]
  split
  · rename_i h
    have hs : S = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun p hp =>
        ((mem_filter.mp hp).2.not_ge (h _ (mem_filter.mp hp).1))
    rw [hs,prod_empty]
  rename_i h
  unfold e396_SmoothAt at h
  push Not at h
  obtain ⟨p,hp,hu⟩ := h
  exact prod_eq_zero (mem_filter.mpr ⟨hp,hu⟩ : p ∈ S) (by norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_sup (u X D n : ℕ) (hX : 0 < X) (hn : 0 < n) (hnX : n ≤ X^2) :
    |e396_roughApprox u X D n| ≤ (2:ℝ)^(2*u) := by
  let T := (e396_roughSet u X D).filter (fun d => d ∣ n)
  have hc : T.card ≤ 2^(2*u) := by
    refine le_trans (card_le_card_of_injOn Nat.primeFactors (t := (e396_large u X n).powerset)
      (fun _ hd => mem_powerset.mpr (e396_rough_sub hn (mem_filter.mp hd).1
        (mem_filter.mp hd).2)) ((e396_rough_inj u X D).mono (filter_subset _ _))) ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (e396_large_card u X n hX hn hnX)
  rw [e396_roughApprox,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [e396_roughCoeff_abs,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc
end
