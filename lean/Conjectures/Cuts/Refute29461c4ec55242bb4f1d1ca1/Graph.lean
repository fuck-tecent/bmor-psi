import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Lattice

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Graph.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## GraphCounting -/

section

/-! Elementary dense bipartite graph estimates, including both orientations. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice
variable {α β : Type*} {A : Finset α} {B : Finset β} {κ L : ℝ}

theorem dense_rows (hκ : 0 < κ) (hl : 0 < L)
    (ha : (A.card:ℝ) ≤ 40*κ) (P : α → Finset β)
    (hp : ∀ a ∈ A, ((P a).card:ℝ) ≤ 40*κ)
    (hs : κ^2 ≤ L*∑ a ∈ A, ((P a).card:ℝ)) :
    ∃ I ⊆ A, κ ≤ 100*L*I.card ∧ ∀ a ∈ I, κ ≤ 100*L*(P a).card := by
  let I := A.filter fun a => κ ≤ 100*L*(P a).card
  have he (a : α) (hu : a ∈ A) :
      100*L*(P a).card ≤ κ + if κ ≤ 100*L*(P a).card then 100*L*(40*κ) else 0 := by
    split
    · linarith only [hκ,mul_le_mul_of_nonneg_left (hp a hu) (by positivity : 0 ≤ 100*L)]
    · linarith
  have h := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  refine ⟨I,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2⟩
  apply le_of_mul_le_mul_left _ hκ
  unfold I
  linarith only [h,hs,mul_le_mul_of_nonneg_right ha hκ.le,sq_nonneg κ]

theorem selection {I : Finset α} (hb : (B.card:ℝ) ≤ 40*κ)
    (hne : B.Nonempty) (p : α → β → Prop)
    (h : ∀ a ∈ I, κ ≤ L*(B.filter (p a)).card) :
    ∃ b ∈ B, (I.card:ℝ) ≤ 40*L*(I.filter (fun a => p a b)).card := by
  apply exists_le_of_sum_le hne
  have he := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hf : (∑ a ∈ I, ((B.filter (p a)).card:ℝ)) =
      ∑ b ∈ B, ((I.filter (fun a => p a b)).card:ℝ) := by
    simp only [card_eq_sum_ones,Nat.cast_sum,sum_filter]
    rw [sum_comm]
  rw [← mul_sum,← hf,sum_const,nsmul_eq_mul]
  linarith only [he,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg I.card)]

theorem sum_neighbours (E : Finset (α × β)) (hs : E ⊆ A ×ˢ B) :
    (E.card:ℝ) = ∑ a ∈ A, ((B.filter fun b => (a,b) ∈ E).card:ℝ) := by
  have he : ((A ×ˢ B).filter (fun e => e ∈ E)) = E := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  conv_lhs => rw [← he]
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_filter,sum_product]

theorem transpose (P : α → Finset β) (hp : ∀ a ∈ A, P a ⊆ B) :
    (∑ a ∈ A, ((P a).card:ℝ)) = ∑ b ∈ B, ((A.filter fun a => b ∈ P a).card:ℝ) := by
  have h := weighted_count hp (fun _ => 1)
  simpa only [fiber,sum_const,nsmul_eq_mul,mul_one,one_mul] using h.symm

theorem box_bounds {κ : ℝ} (hk : 1 ≤ κ) :
    κ ≤ (⌊2*κ⌋₊:ℝ) ∧ (⌊2*κ⌋₊:ℝ) ≤ 2*κ ∧ ((side ⌊2*κ⌋₊).card:ℝ) ≤ 5*κ := by
  have h : (⌊2*κ⌋₊:ℝ) ≤ 2*κ := Nat.floor_le (by linarith)
  rw [side_card]
  push_cast
  exact ⟨by linarith [Nat.lt_floor_add_one (2*κ)],h,by linarith⟩

end IndependentPowerAudit.Graph

end

end

/-! ## GraphRegime -/

section

open Finset Filter
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice

/-- One generous power of K suffices for the losses at either stage of Q6. -/
structure Regime (n : ℕ) (L : ℝ) : Prop where
  large : 100000000 ≤ L
  length : L^200000 ≤ K n
  short : K n ^ 4 ≤ n
  cap : Cap n L

variable {n : ℕ} {L : ℝ}

theorem Regime.one (s : Regime n L) : 1 ≤ L := by linarith only [s.large]
theorem Regime.pos (s : Regime n L) : 0 < L := by linarith only [s.large]
theorem Regime.le_K (s : Regime n L) : L ≤ K n :=
  (le_self_pow₀ s.one (by decide : (200000:ℕ) ≠ 0)).trans s.length
theorem Regime.K_one (s : Regime n L) : 1 ≤ K n := s.one.trans s.le_K
theorem Regime.K_pos (s : Regime n L) : 0 < K n := s.pos.trans_le s.le_K
theorem Regime.n_pos (s : Regime n L) : 0 < (n:ℝ) :=
  (pow_pos s.K_pos 4).trans_le s.short

theorem regime_eventually {c : ℝ} (hc : 0 < c) (hmax : c ≤ 1/10^29) :
    ∀ᶠ n : ℕ in atTop, Regime n ((n:ℝ)^c) := by
  filter_upwards [eventually_ge_atTop 1,absorb 100000000 hc,cap_eventually hc]
    with n hn hv hcap
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  refine ⟨by simpa using hv,?_,?_,hcap⟩
  · rw [← Real.rpow_mul_natCast hn₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    norm_num
    linarith only [hmax]
  · unfold K
    rw [← Real.rpow_mul_natCast hn₀.le]
    apply le_trans _ (Real.rpow_one (n:ℝ)).le
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

theorem graph_cost {D : ℕ} (s : Regime n L) (hd : (D:ℝ) ≤ (L^4)^13) :
    100000000*(D:ℝ)^2*((L^4)^4)^3*L ≤ L^200 := by
  have hl := s.large
  have hp := s.pos
  calc
    _ ≤ L*((L^4)^13)^2*((L^4)^4)^3*L := by gcongr
    _ = L^154 := by ring
    _ ≤ _ := pow_le_pow_right₀ s.one (by decide)

theorem graph_errors {D H : ℕ} {G : ℝ} (s : Regime n L)
    (hh : K n ≤ (H:ℝ)) (hh' : (H:ℝ) ≤ 2*K n) (hg : 1 ≤ G)
    (hc : 100000000*(D:ℝ)^2*G^3*L ≤ L^200) :
    Lattice.budget 3 D H G (L*K n/n) ≤ 1 ∧ maxError 3 H D G (L*K n/n) ≤ L^200/n := by
  have hk := s.K_pos
  have hn := s.n_pos
  have hp := s.pos
  have hG : 0 < G := by linarith
  have hH := hk.trans_le hh
  have h₁ : L^200*K n^2 ≤ n := by
    have he := (pow_le_pow_right₀ s.one (by decide : 200 ≤ 200000)).trans s.length
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
      ((show K n*K n^2 = K n^3 by ring).le.trans
        ((pow_le_pow_right₀ s.K_one (by decide : 3 ≤ 4)).trans s.short))
  constructor
  · unfold Lattice.budget
    push_cast
    field_simp
    apply le_trans _ h₁
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg (K n)))
    calc
      _ ≤ 8192*(D:ℝ)^2*(6*((3:ℝ)+1)*G*(2*K n)*G*(L*K n)) := by
        linarith only [mul_le_mul_of_nonneg_right hh'
          (show 0 ≤ (D:ℝ)^2*G^2*L*K n by positivity)]
      _ = 393216*(D:ℝ)^2*G^2*L*K n^2 := by ring
      _ ≤ _ := by
        have hu : G^2 ≤ G^3 := pow_le_pow_right₀ hg (by decide)
        have h₀ : 393216*(D:ℝ)^2 ≤ 100000000*(D:ℝ)^2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h₀ hu (sq_nonneg G) (by positivity)) hp.le) (sq_nonneg _)
  · unfold maxError
    push_cast
    rw [← mul_div_assoc,div_right_comm,div_le_div_iff_of_pos_right hn,div_le_iff₀ hH]
    have h₀ : 24576*(D:ℝ)^2*G^3*L ≤ L^200 := by
      apply le_trans _ hc
      gcongr
      norm_num
    linarith only [mul_le_mul_of_nonneg_right h₀ hk.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ L^200 by positivity)]

end IndependentPowerAudit.Graph

end

end

/-! ## GraphParameters -/

section

open Finset
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice
variable {n H : ℕ} {L : ℝ}

theorem graph_parameters (s : Regime n L)
    (hh : K n ≤ (H:ℝ)) (hh' : (H:ℝ) ≤ 2*K n) :
    ∃ D : ℕ, ∃ G : ℝ, Parameters 3 H H D H (L^4) G (L*K n/n) ∧
      8*(D:ℝ)*G^2 ≤ L^200 ∧ 8*(D:ℝ)^2*G ≤ L^200 ∧
      maxError 3 H D G (L*K n/n) ≤ L^200/n := by
  let Z := L^4
  let D := ⌈Z^12⌉₊
  have hl := s.large
  have hp := s.pos
  have hL := s.one
  have hz : L ≤ Z := le_self_pow₀ hL (by decide : (4:ℕ) ≠ 0)
  have hz' := hL.trans hz
  have hz₀ : 0 < Z := hp.trans_le hz
  have hg := one_le_pow₀ (n:=4) hz'
  have hk := s.K_pos
  have hn := s.n_pos
  have hH : 0 < H := by exact_mod_cast (hk.trans_le hh)
  have hd : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hD : (D:ℝ) ≤ Z^13 := by
    apply le_trans (ceil_double (one_le_pow₀ hz'))
    rw [show (13:ℕ) = 12+1 by decide,pow_succ' Z 12]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hz]) (by positivity)
  have hhc : Z^14 ≤ (H:ℝ) := by
    unfold Z
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hL (by decide : 4*14 ≤ 200000)).trans (s.length.trans hh)
  have hc := graph_cost s hD
  obtain ⟨hb,he⟩ := graph_errors s hh hh' hg hc
  obtain ⟨hq,hi,_⟩ := cost_controls (k:=1) (by norm_num) hH hd hg hL hc
  refine ⟨D,Z^4,?_,hq,hi,he⟩
  refine ⟨hz',hg,by positivity,hH,le_rfl,hd,?_,hH,le_rfl,?_,?_,?_,?_,hb,?_⟩
  · have h : 16*(D:ℝ) ≤ H := by
      apply le_trans _ hhc
      rw [show Z^14 = Z*Z^13 by ring]
      gcongr
      linarith only [hz,hl]
    exact_mod_cast h
  · have hHn : H ≤ n := by
      have h₂ : 2 ≤ K n := by linarith only [s.le_K,hl]
      have ht : (H:ℝ) ≤ n := hh'.trans ((show 2*K n ≤ K n^2 by rw [sq]; exact mul_le_mul_of_nonneg_right h₂ hk.le).trans
        ((pow_le_pow_right₀ s.K_one (by decide : 2 ≤ 4)).trans s.short))
      exact_mod_cast ht
    exact fun m hm hm' => (s.cap m hm (hm'.trans (Nat.mul_le_mul_left 2 hHn))).trans hz
  · rw [← sq]
    exact Nat.pow_le_pow_right hH (by decide)
  · apply le_trans _ hhc
    calc
      _ ≤ Z*(Z*Z^2)^3 := by gcongr <;> linarith only [hl,hz]
      _ = Z^10 := by ring
      _ ≤ _ := pow_le_pow_right₀ hz' (by decide)
  · apply le_trans _ (Nat.le_ceil (Z^12))
    unfold tupleLoss anchorLoss
    calc
      _ = 1024*Z^7 := by ring
      _ ≤ Z*Z^7 := by gcongr; linarith only [hl,hz]
      _ = Z^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hz' (by decide)
  · exact exception_small (by linarith only [hl,hz])
      ((pow_le_pow_right₀ hz' (by decide : 4 ≤ 14)).trans hhc)

end IndependentPowerAudit.Graph

end

end

/-! ## GraphDifference -/

section

/-! Applying the direct incidence theorem to the difference of two frequencies.
A final averaging selects one common neighbour for the other linear form. -/
open Finset Filter Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice

variable {n H : ℕ} {L : ℝ} {E : Finset (ℤ × ℤ)} {A B C D : ℤ → ℝ}

def graphWeight (n : ℕ) (_ : ℤ) := (5*K n)⁻¹

theorem graph_law (s : Regime n L) (hh : (H:ℝ) ≤ 2*K n)
    (hcard : ((side H).card:ℝ) ≤ 5*K n) :
    Law H (L^4) (side H) id (graphWeight n) := by
  have hk := s.K_pos
  refine ⟨fun _ _ => by unfold graphWeight; positivity,?_,fun _ h => h,?_⟩
  · unfold graphWeight
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hcard
  · intro z hz
    have he : (side H).filter (fun w => id w = z) = {z} := by
      ext w
      simp only [mem_filter,id_eq,mem_singleton]
      exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ hz,h⟩⟩
    rw [he,sum_singleton,graphWeight,← div_eq_mul_inv]
    apply le_trans _ (one_le_pow₀ s.one)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh,hk]

def neighbors (E : Finset (ℤ × ℤ)) (H : ℕ) (k : ℤ) :=
  (side H).filter (fun j => (k,j) ∈ E)

theorem difference_core (s : Regime n L)
    (hh : K n ≤ (H:ℝ)) (hh' : (H:ℝ) ≤ 2*K n)
    (hcard : ((side H).card:ℝ) ≤ 5*K n)
    (he : K n^2/L ≤ E.card)
    (hsub : E ⊆ side H ×ˢ side H)
    (hB : ∀ e ∈ E, NearZ (e.2*B e.1+e.1*D e.2) (L*K n/n)) :
    ∃ I ⊆ side H, K n ≤ L^200*I.card ∧
      (∀ k ∈ I, K n ≤ 100*L*(neighbors E H k).card) ∧
      ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ L^200 ∧
        ∃ θ : ℝ, ∀ k ∈ I, NearZ (m*B k-k*θ) (L^200/n) := by
  have hk := s.K_pos
  have hp := s.pos
  have hl := s.large
  have h₀ : ((side H).card:ℝ) ≤ 40*K n := by linarith only [hcard,hk]
  have h₁ (k) (_ : k ∈ side H) : ((neighbors E H k).card:ℝ) ≤ 40*K n :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h₀
  have h₂ : K n^2 ≤ L*∑ k ∈ side H, ((neighbors E H k).card:ℝ) := by
    rw [div_le_iff₀ hp,mul_comm,sum_neighbours E hsub] at he
    unfold neighbors
    convert he using 1
    congr!
  obtain ⟨S,hS,hs,hd⟩ := dense_rows hk hp h₀ (neighbors E H) h₁ h₂
  obtain ⟨Z,G,par,hq,hi,herr⟩ := graph_parameters s hh hh'
  have h₃ : 500*L ≤ L^4 := by
    apply le_trans _ (pow_le_pow_right₀ s.one (by decide : 2 ≤ 4))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl]) hp.le
  have hsize : (H:ℝ) ≤ L^4*S.card := by
    linarith only [hh',hs,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg S.card),hk]
  let P := fun j => S.filter fun k => (k,j) ∈ E
  have hinc (j) (_ : j ∈ side H) (k) (hj : k ∈ P j) :
      NearZ (k*(-D j)-id j*B k) (L*K n/n) := by
    have h := near_int (hB (k,j) (mem_filter.mp hj).2) (-1)
    simp only [Int.cast_neg,Int.cast_one,abs_neg,abs_one,one_mul,neg_one_mul] at h
    convert h using 1
    simp only [id_eq]
    ring
  have hfreq (k) (hs : k ∈ S) :
      1 ≤ L^4*∑ j ∈ fiber (side H) P k, graphWeight n j := by
    have hf : fiber (side H) P k = neighbors E H k := by
      simp only [fiber,P,mem_filter,hs,true_and,neighbors]
    rw [hf]
    unfold graphWeight
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [hd k hs,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (neighbors E H k).card)]
  obtain ⟨m,hm,hm',α,I,hI,hi',h⟩ := recover_finite par (graph_law s hh' hcard)
    hsize hS (P:=P) (φ:=fun j => -D j) (θ:=B)
    (fun _ _ => filter_subset _ _) hinc hfreq
  refine ⟨I,hI.trans hS,hh.trans (hi'.trans (mul_le_mul_of_nonneg_right hi (by positivity))),
    fun k hk => hd k (hI hk),m,hm,hm'.trans hq,α,?_⟩
  exact fun k hk => by rw [mul_comm (k:ℝ) α]; exact (h k hk).mono herr

theorem difference (s : Regime n L)
    (he : K n^2/L ≤ E.card)
    (h : ∀ e ∈ E, e.1 ∈ side ⌊2*K n⌋₊ ∧ e.2 ∈ side ⌊2*K n⌋₊ ∧
      K n / L ≤ |(e.1:ℝ)| ∧ NearZ (e.1*A e.1+e.2*C e.2) (L*K n/n) ∧
      NearZ (e.2*B e.1+e.1*D e.2) (L*K n/n)) :
    ∃ I ⊆ E.image Prod.fst, K n / L^1000 ≤ I.card ∧
      ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ L^1000 ∧ ∃ θ T : ℝ, ∀ k ∈ I,
        NearZ (m*B k-k*θ) (L^1000/n) ∧ NearZ (k*A k-T) (L^1000*K n/n) := by
  let H := ⌊2*K n⌋₊
  have hp := s.pos
  have hk := s.K_pos
  have hn := s.n_pos
  have hl := s.large
  have hsub : E ⊆ side H ×ˢ side H := fun e he => mem_product.mpr ⟨(h e he).1,(h e he).2.1⟩
  obtain ⟨hh,hh',hc⟩ := box_bounds s.K_one
  obtain ⟨I,_,hi,hd,m,hm,hm',θ,hθ⟩ := difference_core (B:=B) (D:=D)
    s hh hh' hc he hsub (fun e he => (h e he).2.2.2.2)
  have hne : (side H).Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
  have hc' : ((side H).card:ℝ) ≤ 40*K n := by unfold H; linarith only [hc,hk]
  obtain ⟨j,_,hj⟩ := selection (I:=I) (L:=100*L) hc' hne (fun k j => (k,j) ∈ E) (by
    intro k hk
    unfold neighbors at hd
    convert hd k hk using 1
    congr!)
  let J := I.filter (fun k => (k,j) ∈ E)
  have he' := pow_le_pow_right₀ s.one (by decide : 200 ≤ 1000)
  refine ⟨J,?_,?_,m,hm,hm'.trans he',θ,-(j*C j),?_⟩
  · intro k hk
    exact mem_image.mpr ⟨(k,j),(mem_filter.mp hk).2,rfl⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    have hj' : (I.card:ℝ) ≤ 40*(100*L)*J.card := by
      unfold J
      convert hj using 1
      congr!
    calc
      _ ≤ L^200*(40*(100*L)*J.card) :=
        hi.trans (mul_le_mul_of_nonneg_left hj' (by positivity))
      _ = 4000*L^201*J.card := by ring
      _ ≤ L*L^201*J.card := by gcongr; linarith only [hl]
      _ = L^202*J.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ s.one (by decide : 202 ≤ 1000)) (by positivity)
  · intro k hk
    obtain ⟨hk,hkj⟩ := mem_filter.mp hk
    refine ⟨(hθ k hk).mono (by gcongr),?_⟩
    rw [sub_neg_eq_add]
    exact (h (k,j) hkj).2.2.2.1.mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ s.one (by decide)) (by positivity)) hn.le)

theorem graph_difference {c : ℝ} (hc : 0 < c) (hmax : c ≤ 1/10^33) :
    ∀ᶠ n : ℕ in atTop,
      let R := (n:ℝ)^c
      let W := R^1000
      ∀ (E : Finset (ℤ × ℤ)) (A B C D : ℤ → ℝ), (K n)^2 / R ≤ E.card →
      (∀ e ∈ E, e.1 ∈ side ⌊2*K n⌋₊ ∧ e.2 ∈ side ⌊2*K n⌋₊ ∧
        K n / R ≤ |(e.1:ℝ)| ∧ NearZ (e.1*A e.1+e.2*C e.2) (R*K n/n) ∧
        NearZ (e.2*B e.1+e.1*D e.2) (R*K n/n)) →
      ∃ I ⊆ E.image Prod.fst, K n / W ≤ I.card ∧
        ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ W ∧ ∃ θ T : ℝ, ∀ k ∈ I,
          NearZ (m*B k-k*θ) (W/n) ∧ NearZ (k*A k-T) (W*K n/n) := by
  filter_upwards [regime_eventually hc (by linarith)] with n s
  exact fun _ _ _ _ _ => difference s

end IndependentPowerAudit.Graph

end

end

/-! ## GraphLinear -/

section

/-! A common elementary linear test, with or without previously chosen multipliers. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice
variable {n : ℕ} {L V M X x : ℝ} {J : Finset ℤ}

theorem in_box {z : ℤ} {k : ℝ} (h : |(z:ℝ)| ≤ k) : z ∈ side ⌈k⌉₊ := by
  apply mem_Icc.mpr
  apply abs_le.mp
  exact_mod_cast h.trans (Nat.le_ceil k)

theorem linear_scales (s : Regime n L)
    (hv : 1 ≤ V) (hv' : V ≤ L^30000)
    (hx : 0 ≤ X) (hx' : X ≤ L^30000*K n/n) :
    ∃ D N : ℕ, 0 < D ∧ 16*D ≤ N ∧ 16*K n ≤ (N:ℝ) ∧ (N:ℝ)*V ≤ D*K n ∧
      8*(D:ℝ) ≤ L*V ∧ 1024*(D:ℝ)^2*(X*K n) ≤ 1 ∧
      256*(D:ℝ)^2*(X*K n)/N ≤ L*V^2*X := by
  let D := ⌈32*V⌉₊
  let N := ⌈16*K n⌉₊
  have hl := s.large
  have hp := s.pos
  have hk := s.K_pos
  have hk' := s.K_one
  have hn := s.n_pos
  have hv₀ : 0 < V := by linarith
  have hD : 32*V ≤ (D:ℝ) := Nat.le_ceil _
  have hN : 16*K n ≤ (N:ℝ) := Nat.le_ceil _
  have hd : (D:ℝ) ≤ 64*V :=
    (ceil_double (by linarith only [hv] : 1 ≤ 32*V)).trans_eq (by ring)
  have hN' : (N:ℝ) ≤ 32*K n :=
    (ceil_double (by linarith only [hk'] : 1 ≤ 16*K n)).trans_eq (by ring)
  have hq : (D:ℝ)^2 ≤ (64*V)^2 := pow_le_pow_left₀ (by positivity) hd 2
  refine ⟨D,N,Nat.ceil_pos.mpr (by positivity),?_,hN,?_,?_,?_,?_⟩
  · have hu : L*V ≤ K n := by
      apply le_trans _ s.length
      apply le_trans (mul_le_mul_of_nonneg_left hv' hp.le)
      rw [← pow_succ']
      exact pow_le_pow_right₀ s.one (by decide)
    have h : 16*(D:ℝ) ≤ N := by
      linarith only [hd,hu,hN,mul_le_mul_of_nonneg_right hl hv₀.le,hv₀]
    exact_mod_cast h
  · linarith only [mul_le_mul_of_nonneg_right hN' hv₀.le,mul_le_mul_of_nonneg_right hD hk.le]
  · linarith only [hd,mul_le_mul_of_nonneg_right hl hv₀.le,hv₀]
  · have he : 4194304*V^2 ≤ L^60001 := by
      calc
        _ ≤ L*(L^30000)^2 := by
          exact mul_le_mul (by linarith only [hl]) (pow_le_pow_left₀ hv₀.le hv' 2)
            (sq_nonneg _) hp.le
        _ = L^60001 := by ring
    have he' : 1024*(D:ℝ)^2 ≤ L^60001 := by linarith only [hq,he]
    apply le_trans (mul_le_mul he' (mul_le_mul_of_nonneg_right hx' hk.le)
      (by positivity) (by positivity))
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hn,one_mul]
    calc
      _ = L^90001*(K n)^2 := by ring
      _ ≤ K n*(K n)^2 := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ s.one (by decide : 90001 ≤ 200000)).trans s.length) (sq_nonneg _)
      _ = K n^3 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hk' (by decide : 3 ≤ 4)).trans s.short
  · rw [div_le_iff₀ (by linarith only [hN,hk])]
    have he : 256*(D:ℝ)^2 ≤ L*V^2 := by
      linarith only [hq,mul_le_mul_of_nonneg_right hl (sq_nonneg V),sq_nonneg V]
    have he' : K n ≤ (N:ℝ) := by linarith only [hN,hk]
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right he hx) he' hk.le (by positivity)

theorem linear_test (s : Regime n L)
    (hv : 1 ≤ V) (hv' : V ≤ L^30000) (hx : 0 ≤ X) (hx' : X ≤ L^30000*K n/n)
    (hj : K n ≤ V*J.card) (hbox : ∀ j ∈ J, |(j:ℝ)| ≤ 16*K n)
    (h : ∀ j ∈ J, NearZ (j*x) (X*K n)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L*V ∧ NearZ (q*x) (L*V^2*X) := by
  have hk := s.K_pos
  obtain ⟨D,N,hd,hn,hN,hD,hq,hs,he⟩ := linear_scales s hv hv' hx hx'
  have hb : J ⊆ side N := by
    intro j hj
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast (hbox j hj).trans hN))
  have hm : N ≤ D*J.card := by
    have h : (N:ℝ) ≤ D*(J.card:ℝ) := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < V)
      linarith only [hD,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg D)]
    exact_mod_cast h
  obtain ⟨q,h₁,h₂,h₃⟩ := simultaneous_linear hb hm hd hn (by positivity) hs
  exact ⟨q,h₁,(show (q:ℝ) ≤ 8*D by exact_mod_cast h₂).trans hq,(h₃ _ h).mono he⟩

theorem multiplier_test (s : Regime n L)
    (hv : 1 ≤ V) (hm : 1 ≤ M) (hv' : V*M ≤ L^30000)
    (hx : 0 ≤ X) (hx' : X ≤ L^30000*K n/n)
    (hj : K n ≤ V*J.card) (hbox : ∀ j ∈ J, |(j:ℝ)| ≤ 16*K n)
    (h : ∀ j ∈ J, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ M ∧ NearZ (j*(q*x)) (X*K n)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L*(V*M)*M ∧ NearZ (q*x) (L*(V*M)^2*X) := by
  have hm₀ : 0 < M := by linarith
  have hv₀ : 0 < V := by linarith
  have hp := s.pos
  have h' (j) (hj : j ∈ J) :
      ∃ q : ℕ, 0 < q ∧ q ≤ ⌊M⌋₊ ∧ NearZ (j*(q*x)) (X*K n) := by
    obtain ⟨q,hq,hq',he⟩ := h j hj
    exact ⟨q,hq,Nat.le_floor hq',he⟩
  obtain ⟨q,hq,hq',B,hB,hb,hfit⟩ := many_equal (Nat.floor_pos.mpr hm) h'
  have hq₀ : (q:ℝ) ≤ M := (Nat.cast_le.mpr hq').trans (Nat.floor_le hm₀.le)
  have hd : K n ≤ V*M*B.card := by
    rw [mul_assoc]
    exact hj.trans (mul_le_mul_of_nonneg_left
      ((show (J.card:ℝ) ≤ ⌊M⌋₊*(B.card:ℝ) by exact_mod_cast hb).trans
        (mul_le_mul_of_nonneg_right (Nat.floor_le hm₀.le) (by positivity))) hv₀.le)
  obtain ⟨p,hp',hpm,he⟩ := linear_test s (one_le_mul_of_one_le_of_one_le hv hm) hv' hx hx'
    hd (fun j hj => hbox j (hB hj)) hfit
  refine ⟨p*q,Nat.mul_pos hp' hq,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul hpm hq₀ (by positivity) (by positivity)
  · rw [Nat.cast_mul,mul_assoc]
    exact he

end IndependentPowerAudit.Graph

end

end

/-! ## GraphFibers -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice
variable {n : ℕ} {L : ℝ} {J : Finset ℤ}

theorem dense_fibers {α β : Type*} {A : Finset α} {B : Finset β} (s : Regime n L)
    (P : α → Finset β) (hsub : ∀ a ∈ A, P a ⊆ B)
    (ha : (A.card:ℝ) ≤ 40*K n) (hb : (B.card:ℝ) ≤ 40*K n)
    (ha' : K n ≤ L^300*A.card) (h : ∀ a ∈ A, K n ≤ L^300*(P a).card) :
    ∃ I ⊆ B, K n ≤ L^601*I.card ∧
      ∀ b ∈ I, ∃ S ⊆ A, K n ≤ L^601*S.card ∧ ∀ a ∈ S, b ∈ P a := by
  have hp := s.pos
  have hk := s.K_pos
  let F := fun b => A.filter fun a => b ∈ P a
  have hf (b) (_ : b ∈ B) : ((F b).card:ℝ) ≤ 40*K n :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ha
  have hsum := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← mul_sum,transpose P hsub] at hsum
  have ht : K n^2 ≤ L^600*∑ b ∈ B, ((F b).card:ℝ) := by
    change (A.card:ℝ)*K n ≤ L^300*∑ b ∈ B, ((F b).card:ℝ) at hsum
    linarith only [mul_le_mul_of_nonneg_right ha' hk.le,
      mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ L^300)]
  obtain ⟨I,hI,hi,hd⟩ := dense_rows hk (by positivity) hb F hf ht
  have he : 100*L^600 ≤ L^601 := by
    rw [pow_succ' L 600]
    exact mul_le_mul_of_nonneg_right (by linarith only [s.large]) (by positivity)
  refine ⟨I,hI,hi.trans (mul_le_mul_of_nonneg_right he (by positivity)),?_⟩
  intro b hb
  exact ⟨F b,filter_subset _ _,(hd b hb).trans (mul_le_mul_of_nonneg_right he (by positivity)),
    fun _ ha => (mem_filter.mp ha).2⟩

theorem bounded_diff {x y : ℤ} {k : ℝ}
    (hx : x ∈ side ⌊2*k⌋₊) (hy : y ∈ side ⌊2*k⌋₊) (hk : 1 ≤ k) :
    x-y ∈ side ⌊4*k⌋₊ := by
  have h₀ : |((x-y:ℤ):ℝ)| ≤ 4*k := by
    rw [Int.cast_sub]
    linarith only [abs_sub (x:ℝ) y,abs_le_side hx,abs_le_side hy,(box_bounds hk).2.1]
  have h₁ : (x-y).natAbs ≤ ⌊4*k⌋₊ := by
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact h₀
  exact mem_Icc.mpr (by omega)

theorem wide_card {k : ℝ} (hk : 1 ≤ k) : ((side ⌊4*k⌋₊).card:ℝ) ≤ 40*k := by
  rw [side_card]
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ 4*k)]

theorem narrow_card {k : ℝ} (hk : 1 ≤ k) (hj : J ⊆ side ⌊2*k⌋₊) :
    (J.card:ℝ) ≤ 40*k :=
  (Nat.cast_le.mpr (card_le_card hj)).trans (by linarith [(box_bounds hk).2.2])

theorem popular_gaps (s : Regime n L)
    (hj : J ⊆ side ⌊2*K n⌋₊) (hd : K n ≤ L^300*J.card) :
    ∃ I ⊆ side ⌊4*K n⌋₊, K n ≤ L^601*I.card ∧ ∀ h ∈ I,
      ∃ S ⊆ J, K n ≤ L^601*S.card ∧ ∀ k ∈ S, k+h ∈ J := by
  let P := fun k => J.image (fun j => j-k)
  have hsub (k) (hk : k ∈ J) : P k ⊆ side ⌊4*K n⌋₊ := by
    intro h hh
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hh
    exact bounded_diff (hj hj') (hj hk) s.K_one
  have hsize (k) (_ : k ∈ J) : K n ≤ L^300*(P k).card := by
    unfold P
    rw [card_image_of_injective _ (fun _ _ h => by omega)]
    exact hd
  obtain ⟨I,hI,hi,h⟩ := dense_fibers s P hsub (narrow_card s.K_one hj)
    (wide_card s.K_one) hd hsize
  refine ⟨I,hI,hi,?_⟩
  intro v hv
  obtain ⟨S,hS,hs,hv'⟩ := h v hv
  refine ⟨S,hS,hs,?_⟩
  intro k hk
  obtain ⟨j,hj',rfl⟩ := mem_image.mp (hv' k hk)
  rwa [show k+(j-k) = j by omega]

end IndependentPowerAudit.Graph

end

end

/-! ## GraphQuadratic -/

section

/-! A quadratic test from two applications of the linear test. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice
variable {n : ℕ} {L : ℝ} {J : Finset ℤ} {d : ℤ} {U T : ℝ}

theorem narrow_abs {k : ℝ} (hk : 1 ≤ k) {z : ℤ} (hz : z ∈ side ⌊2*k⌋₊) :
    |(z:ℝ)| ≤ 2*k := (abs_le_side hz).trans (box_bounds hk).2.1

theorem wide_abs {k : ℝ} (hk : 1 ≤ k) {z : ℤ} (hz : z ∈ side ⌊4*k⌋₊) :
    |(z:ℝ)| ≤ 16*k :=
  (abs_le_side hz).trans (by linarith [Nat.floor_le (by linarith : 0 ≤ 4*k)])

theorem quadratic_gap (s : Regime n L)
    (hj : J ⊆ side ⌊2*K n⌋₊) (hj' : ∀ k ∈ J, k+d ∈ side ⌊2*K n⌋₊)
    (ht : ∀ k ∈ J, NearZ ((k:ℝ)*(k+d:ℤ)*U+d*T) (L^2*(K n)^2/n))
    {h : ℤ} {S : Finset ℤ} (hS : S ⊆ J) (hs : K n ≤ L^601*S.card)
    (hh : ∀ k ∈ S, k+h ∈ J) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^602 ∧ NearZ (h*(q*U)) (L^1206/n*K n) := by
  let f := fun k : ℤ => (k+d)+(k+h)
  have hi : Function.Injective f := by intro a b he; unfold f at he; omega
  have h₀ : K n ≤ L^601*(S.image f).card := by rwa [card_image_of_injective _ hi]
  have hk := s.K_pos
  have hp := s.pos
  have hn := s.n_pos
  have hbox (z) (hz : z ∈ S.image f) : |(z:ℝ)| ≤ 16*K n := by
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hz
    unfold f
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans ((add_le_add
      (narrow_abs s.K_one (hj' k (hS hk'))) (narrow_abs s.K_one (hj (hh k hk')))).trans
      (by linarith only [hk]))
  have ht' (z) (hz : z ∈ S.image f) : NearZ (z*(h*U)) (L^3*K n/n*K n) := by
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hz
    have hw := (ht (k+h) (hh k hk')).sub (ht k (hS hk'))
    have he : ((k+h:ℤ):ℝ)*(k+h+d:ℤ)*U+d*T-((k:ℝ)*(k+d:ℤ)*U+d*T) = (f k:ℝ)*(h*U) := by
      unfold f
      push_cast
      ring
    rw [he] at hw
    apply hw.mono
    rw [← two_mul,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right hn]
    have hu : 2*L^2 ≤ L^3 := by
      rw [pow_succ' L 2]
      exact mul_le_mul_of_nonneg_right (by linarith only [s.large]) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (K n))]
  obtain ⟨q,hq,hq',he⟩ := linear_test s (one_le_pow₀ s.one)
    (pow_le_pow_right₀ s.one (by decide : 601 ≤ 30000)) (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ s.one (by decide : 3 ≤ 30000)) hk.le) hn.le) h₀ hbox ht'
  refine ⟨q,hq,hq'.trans_eq (by ring),?_⟩
  convert he using 1 <;> ring

theorem quadratic_test (s : Regime n L)
    (hj : J ⊆ side ⌊2*K n⌋₊) (hd : K n ≤ L^300*J.card)
    (hj' : ∀ k ∈ J, k+d ∈ side ⌊2*K n⌋₊)
    (ht : ∀ k ∈ J, NearZ ((k:ℝ)*(k+d:ℤ)*U+d*T) (L^2*(K n)^2/n)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^1806 ∧ NearZ (q*U) (L^3613/n) := by
  have hk := s.K_pos
  have hp := s.pos
  have hn := s.n_pos
  obtain ⟨I,hI,hi,h⟩ := popular_gaps s hj hd
  have hfit (v) (hv : v ∈ I) :
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^602 ∧ NearZ (v*(q*U)) (L^1206/n*K n) := by
    obtain ⟨S,hS,hs,hh⟩ := h v hv
    exact quadratic_gap s hj hj' ht hS hs hh
  have he : L^601*L^602 ≤ L^30000 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ s.one (by decide)
  have he' : L^1206/n ≤ L^30000*K n/n :=
    div_le_div_of_nonneg_right ((pow_le_pow_right₀ s.one (by decide : 1206 ≤ 30000)).trans
      (le_mul_of_one_le_right (by positivity) s.K_one)) hn.le
  obtain ⟨q,hq,hq',hr⟩ := multiplier_test s (one_le_pow₀ s.one) (one_le_pow₀ s.one)
    he (by positivity) he' hi (fun _ hv => wide_abs s.K_one (hI hv)) hfit
  exact ⟨q,hq,hq'.trans_eq (by ring),hr.mono (by exact le_of_eq (by ring))⟩

end IndependentPowerAudit.Graph

end

end

/-! ## GraphIdentities -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice

variable {n : ℕ} {L T U : ℝ} {d k : ℤ} {I J : Finset ℤ} {A : ℤ → ℝ}

theorem sum_identities (s : Regime n L)
    (hk : k ∈ side ⌊2*K n⌋₊) (hk' : k+d ∈ side ⌊2*K n⌋₊)
    (h₀ : NearZ (k*A k-T) (L*K n/n))
    (h₁ : NearZ ((k+d:ℤ)*A (k+d)-T) (L*K n/n))
    (he : NearZ (A (k+d)-A k-U) 0) :
    NearZ (d*A k+(k+d:ℤ)*U) (2*(L*K n/n)) ∧
    NearZ ((k:ℝ)*(k+d:ℤ)*U+d*T) (L^2*(K n)^2/n) := by
  have h : NearZ (d*A k+(k+d:ℤ)*U) (2*(L*K n/n)) := by
    have hh := (h₁.sub h₀).sub (near_int he (k+d))
    rw [mul_zero,add_zero,← two_mul] at hh
    convert hh using 1
    push_cast
    ring
  refine ⟨h,?_⟩
  have hp := s.pos
  have hn := s.n_pos
  have hm := s.K_pos
  have hκ := narrow_abs s.K_one hk
  have hd : |(d:ℝ)| ≤ 4*K n := by
    have h₃ := narrow_abs s.K_one hk'
    rw [Int.cast_add] at h₃
    rw [show (d:ℝ) = (k+d:ℝ)-k by ring]
    linarith only [hκ,h₃,abs_sub ((k:ℝ)+d) (k:ℝ)]
  have hw := (near_int h k).sub (near_int h₀ d)
  have heq : k*(d*A k+(k+d:ℤ)*U)-d*(k*A k-T) =
      (k:ℝ)*(k+d:ℤ)*U+d*T := by ring
  rw [heq] at hw
  apply hw.mono
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right hκ (by positivity))
    (mul_le_mul_of_nonneg_right hd (by positivity)))
  rw [le_div_iff₀ hn]
  field_simp
  linarith only [s.large]

theorem sum_clean {q : ℕ} (s : Regime n L) (hq : (q:ℝ) ≤ L^1806)
    (hu : NearZ (q*U) (L^3613/n)) (hk' : k+d ∈ side ⌊2*K n⌋₊)
    (h : NearZ (d*A k+(k+d:ℤ)*U) (2*(L*K n/n))) :
    NearZ (d*(q*A k)) (L^3614/n*K n) := by
  have hp := s.pos
  have hn := s.n_pos
  have hm := s.K_pos
  have h₀ := (h.scale hq).sub (near_int hu (k+d))
  rw [show q*(d*A k+(k+d:ℤ)*U)-(k+d:ℤ)*(q*U) = d*(q*A k) by ring] at h₀
  apply h₀.mono
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (narrow_abs s.K_one hk') (by positivity)))
  have h₁ : 2*L^1807+2*L^3613 ≤ L^3614 := by
    have hh : 4*L^3613 ≤ L^3614 := by
      rw [pow_succ' L 3613]
      exact mul_le_mul_of_nonneg_right (by linarith only [s.large]) (by positivity)
    linarith only [hh,pow_le_pow_right₀ s.one (by decide : 1807 ≤ 3613)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ hn.le) hm.le)
  exact le_of_eq (by ring)

theorem resolve_step (s : Regime n L)
    (hj : J ⊆ side ⌊2*K n⌋₊) (hd : K n ≤ L^300*J.card)
    (hj' : ∀ k ∈ J, k+d ∈ side ⌊2*K n⌋₊)
    (h₀ : ∀ k ∈ J, NearZ (k*A k-T) (L*K n/n))
    (h₁ : ∀ k ∈ J, NearZ ((k+d:ℤ)*A (k+d)-T) (L*K n/n))
    (he : ∀ k ∈ J, NearZ (A (k+d)-A k-U) 0) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^1806 ∧
      ∀ k ∈ J, NearZ (d*(q*A k)) (L^3614/n*K n) := by
  have h (k) (hk : k ∈ J) :=
    sum_identities s (hj hk) (hj' k hk) (h₀ k hk) (h₁ k hk) (he k hk)
  obtain ⟨q,hq,hq',hu⟩ := quadratic_test s hj hd hj' (fun k hk => (h k hk).2)
  exact ⟨q,hq,hq',fun k hk => sum_clean s hq' hu (hj' k hk) (h k hk).1⟩

end IndependentPowerAudit.Graph

end

end

/-! ## GraphSum -/

section

/-! The sum of frequencies. Only the common slope, not the rational offset,
must be independent of the vertex. -/
open Finset Filter Classical
noncomputable section
namespace IndependentPowerAudit.Graph
open IndependentPowerAudit.Lattice
variable {n m : ℕ} {L θ T : ℝ} {I DS : Finset ℤ} {A B X U : ℤ → ℝ}

theorem resolve_vertex (s : Regime n L) {R : Finset ℤ} {x : ℝ}
    (hr : R ⊆ side ⌊4*K n⌋₊) (hsize : K n ≤ L^601*R.card)
    (h : ∀ d ∈ R, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^1806 ∧
      NearZ (d*(q*x)) (L^3614/n*K n)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^4214 ∧ NearZ (q*x) (L^8429/n) := by
  have hp := s.pos
  have hn := s.n_pos
  have he : L^601*L^1806 ≤ L^30000 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ s.one (by decide)
  have he' : L^3614/n ≤ L^30000*K n/n :=
    div_le_div_of_nonneg_right ((pow_le_pow_right₀ s.one (by decide : 3614 ≤ 30000)).trans
      (le_mul_of_one_le_right (by positivity) s.K_one)) hn.le
  obtain ⟨q,hq,hq',hf⟩ := multiplier_test s (one_le_pow₀ s.one) (one_le_pow₀ s.one)
    he (by positivity) he' hsize (fun _ hd => wide_abs s.K_one (hr hd)) h
  exact ⟨q,hq,hq'.trans_eq (by ring),hf.mono (le_of_eq (by ring))⟩

theorem resolve_sum (s : Regime n L)
    (hi : ∀ k ∈ I, k ∈ side ⌊2*K n⌋₊ ∧ NearZ (k*A k-T) (L*K n/n))
    (hds : K n / L^300 ≤ DS.card)
    (h : ∀ d ∈ DS, ∃ J ⊆ I, K n / L^300 ≤ J.card ∧
      ∀ k ∈ J, k+d ∈ I ∧ NearZ (A (k+d)-A k-U d) 0) :
    ∃ J ⊆ I, K n ≤ L^601*J.card ∧ ∀ k ∈ J,
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ L^4214 ∧ NearZ (q*A k) (L^8429/n) := by
  choose! P hP hsize hfit using h
  have hp := s.pos
  have hk := s.K_pos
  have hi' : I ⊆ side ⌊2*K n⌋₊ := fun k hk => (hi k hk).1
  have hd' : DS ⊆ side ⌊4*K n⌋₊ := by
    intro d hd
    have hne : (P d).Nonempty := card_pos.mp (by
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < K n/L^300) (hsize d hd)))
    obtain ⟨k,hk⟩ := hne
    have he := bounded_diff (hi' (hfit d hd k hk).1) (hi' (hP d hd hk)) s.K_one
    rwa [show k+d-k = d by omega] at he
  have hdcard : (DS.card:ℝ) ≤ 40*K n :=
    (Nat.cast_le.mpr (card_le_card hd')).trans (wide_card s.K_one)
  have hs (d) (hd : d ∈ DS) : K n ≤ L^300*(P d).card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hsize d hd)
  rw [div_le_iff₀ (by positivity),mul_comm] at hds
  obtain ⟨J,hJ,hc,hs'⟩ := dense_fibers s P hP hdcard (narrow_card s.K_one hi') hds hs
  refine ⟨J,hJ,hc,?_⟩
  intro k hk
  obtain ⟨R,hR,hr,h⟩ := hs' k hk
  apply resolve_vertex s (hR.trans hd') hr
  intro d hd
  have h₀ := hfit d (hR hd)
  obtain ⟨q,hq,hq',hQ⟩ := resolve_step (T:=T) (A:=A) (U:=U d) s
    ((hP _ (hR hd)).trans hi') (hs _ (hR hd))
    (fun z hz => hi' (h₀ z hz).1) (fun z hz => (hi z (hP _ (hR hd) hz)).2)
    (fun z hz => (hi (z+d) (h₀ z hz).1).2) (fun z hz => (h₀ z hz).2)
  exact ⟨q,hq,hq',hQ k (h d hd)⟩

theorem combine (s : Regime n L) (hm : 0 < m) (hm' : (m:ℝ) ≤ L)
    {k : ℤ} {x a b : ℝ} {q : ℕ}
    (hx : 2*x = a+b)
    (hb : NearZ (m*b-k*θ) (L/n))
    (hq : 0 < q) (hq' : (q:ℝ) ≤ L^4214) (ha : NearZ (q*a) (L^8429/n)) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ L^100000 ∧ NearZ (d*(x-k*(θ/(2*m)))) (L^100000/n) := by
  have hp := s.pos
  have hn := s.n_pos
  have hm₀ : (m:ℝ) ≠ 0 := by positivity
  have h₂ : 2 ≤ L := by linarith only [s.large]
  refine ⟨2*m*q,by positivity,?_,?_⟩
  · push_cast
    calc
      _ ≤ L*L*L^4214 := mul_le_mul (mul_le_mul h₂ hm' (by positivity) hp.le)
        hq' (by positivity) (by positivity)
      _ = L^4216 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.one (by decide)
  have h := near_add (ha.scale hm') (hb.scale hq')
  have he : ((2*m*q:ℕ):ℝ)*(x-k*(θ/(2*m))) = (m:ℝ)*(q*a)+q*(m*b-k*θ) := by
    push_cast
    field_simp
    linarith only [congrArg (fun z : ℝ => z*m) hx]
  rw [he]
  apply h.mono
  calc
    _ = (L^8430+L^4215)/n := by ring
    _ ≤ (2*L^8430)/n := div_le_div_of_nonneg_right
      (by linarith only [pow_le_pow_right₀ s.one (by decide : 4215 ≤ 8430)]) hn.le
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply le_trans (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ L^8430))
      rw [← pow_succ']
      exact pow_le_pow_right₀ s.one (by decide)

theorem graph_sum {c : ℝ} (hc : 0 < c) (hmax : c ≤ 1/10^29) :
    ∀ᶠ n : ℕ in atTop,
      let W := (n:ℝ)^c
      let V := W^100000
      ∀ (I : Finset ℤ) (A B X : ℤ → ℝ) (m : ℕ) (θ T : ℝ),
      0 < m → (m:ℝ) ≤ W →
      (∀ k ∈ I, k ∈ side ⌊2*K n⌋₊ ∧ NearZ (m*B k-k*θ) (W/n) ∧
        NearZ (k*A k-T) (W*K n/n) ∧ 2*X k=A k+B k) →
      ∀ (DS : Finset ℤ) (U : ℤ → ℝ), K n / W^300 ≤ DS.card →
        (∀ d ∈ DS, ∃ J ⊆ I, K n / W^300 ≤ J.card ∧
          ∀ k ∈ J, k+d ∈ I ∧ NearZ (A (k+d)-A k-U d) 0) →
      ∃ I' ⊆ I, K n / V ≤ I'.card ∧ ∃ θ : ℝ, ∀ k ∈ I',
        ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ V ∧ NearZ (d*(X k-k*θ)) (V/n) := by
  filter_upwards [regime_eventually hc hmax] with n s
  intro W V I A B X m θ T hm hm' hi DS U hds h
  obtain ⟨J,hJ,hs,hfit⟩ := resolve_sum s
    (fun k hk => ⟨(hi k hk).1,(hi k hk).2.2.1⟩) hds h
  have hp : 0 < W := s.pos
  refine ⟨J,hJ,?_,θ/(2*m),?_⟩
  · unfold V
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ s.one (by decide : 601 ≤ 100000)) (by positivity))
  intro k hk
  obtain ⟨q,hq,hq',ha⟩ := hfit k hk
  exact combine s hm hm' (hi k (hJ hk)).2.2.2 (hi k (hJ hk)).2.1 hq hq' ha

end IndependentPowerAudit.Graph

end

end
