import Conjectures.BenGreen.ParityPredecessor.TIIGrid53

noncomputable section
open Finset Filter
open scoped Classical
namespace BG53.TII

def tops (H n : ℕ) := (H-1)/n

lemma prodTop {H n m : ℕ} (hH : 0 < H) (hn : 0 < n) :
    m ≤ tops H n ↔ m*n < H := by
  rw [tops, Nat.le_div_iff_mul_le hn]
  omega

def rect (H : ℕ) (a g : ℕ → ℝ) (L T Q : ℝ) : Prop :=
  ∀ M N : ℕ, T ≤ M → T ≤ N → M*N ≤ H → ∀ b' : ℕ → ℝ,
    (∀ n ∈ Ioc N (2*N), |b' n| ≤ L) →
    (∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), b' n ≠ 0 → m*n < H) →
    |∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), a m * b' n * g (m*n)| ≤ Q

lemma term (a b g L : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ L) (hg : |g| ≤ 1) :
    |a * b * g| ≤ L := by
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hg).trans
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hb)

lemma slab (H W N G k j : ℕ) (a b g : ℕ → ℝ) (L T Q : ℝ)
    (hH : 0 < H) (hNH : 2*N ≤ H) (hN : 0 < N) (hNW : W ≤ N) (htN : T ≤ N)
    (hk : H ≤ 2^k) (hL : 0 ≤ L) (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hsmall : (2*T+1)*(N*L) ≤ Q)
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n ∈ Ioc W H, |b n| ≤ L) (hg : ∀ n, |g n| ≤ 1)
    (h : rect H a g L T Q) :
    |∑ n ∈ Ioc N (2*N), if cell W (tops H) G n j then
        ∑ m ∈ Ioc W (W+j*G), a m * b n * g (m*n) else 0| ≤ 2*(2*(k:ℝ)+1)*Q := by
  by_cases hex : ∃ n ∈ Ioc N (2*N), cell W (tops H) G n j
  · obtain ⟨n0,hn0,hc0⟩ := hex
    have hN0 := (mem_Ioc.mp hn0).1
    have htop := (prodTop hH (by omega : 0 < n0)).mp (cell_le hc0)
    have hle := (Nat.le_mul_of_pos_right (W+j*G) (by omega : 0 < n0)).trans htop.le
    let b' := fun n => if cell W (tops H) G n j then b n else 0
    have hbb : ∀ n ∈ Ioc N (2*N), |b' n| ≤ L := by
      intro n hn
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
      dsimp [b']
      split
      · exact hb n (mem_Ioc.mpr ⟨hNW.trans_lt hl, hr.trans hNH⟩)
      · simpa using hL
    have hf : ∀ m, |∑ n ∈ Ioc N (2*N), a m * b' n * g (m*n)| ≤ (N:ℝ)*L := by
      intro m
      have hcard : (Ioc N (2*N)).card = N := by rw [Nat.card_Ioc]; omega
      simpa only [hcard] using sumBound (Ioc N (2*N)) (fun n => a m * b' n * g (m*n)) L
        (fun n hn => term _ _ _ _ (ha _) (hbb n hn) (hg _))
    have eq : (∑ n ∈ Ioc N (2*N), if cell W (tops H) G n j then
        ∑ m ∈ Ioc W (W+j*G), a m * b n * g (m*n) else 0) =
        ∑ m ∈ Ioc W (W+j*G), ∑ n ∈ Ioc N (2*N), a m * b' n * g (m*n) := by
      symm
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      by_cases hc : cell W (tops H) G n j <;> simp [b', hc]
    rw [eq]
    refine interval _ T _ Q hT (by positivity) hsmall hf k W (W+j*G)
      (Nat.le_add_right _ _) (hle.trans hk) ?_
    intro M hM hMy
    have hMN : M*N ≤ H := (Nat.mul_le_mul (by omega : M ≤ W+j*G) hN0.le).trans htop.le
    refine h M N hM htN hMN b' hbb ?_
    intro m hm n hn hn'
    have hc : cell W (tops H) G n j := by
      by_contra hc
      exact hn' (ite_eq_right hc)
    have hnpos : 0 < n := lt_trans hN (mem_Ioc.mp hn).1
    exact (prodTop hH hnpos).mp ((mem_Ioc.mp hm).2.trans (hMy.trans (cell_le hc)))
  · push Not at hex
    rw [sum_eq_zero (fun n hn => ite_eq_right (hex n hn)), abs_zero]
    positivity

lemma block (H W N k J : ℕ) (a b g : ℕ → ℝ) (L T Q : ℝ)
    (hH : 0 < H) (hW : 2 ≤ W) (hNW : W ≤ N) (htW : T ≤ W)
    (hk : H ≤ 2^k) (hJ : 0 < J) (hL : 0 ≤ L) (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hsmall : ∀ N : ℕ, W*N ≤ H → (2*T+1)*(N*L) ≤ Q)
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n ∈ Ioc W H, |b n| ≤ L) (hg : ∀ n, |g n| ≤ 1)
    (h : rect H a g L T Q) :
    |∑ n ∈ Ioc N (2*N), ∑ m ∈ Ioc W (tops H n), a m * b n * g (m*n)| ≤
      J*(2*(2*(k:ℝ)+1)*Q) + H*L/J := by
  have hN : 0 < N := by omega
  by_cases hx : W*N ≤ H
  · have hNH : 2*N ≤ H := (Nat.mul_le_mul_right N hW).trans hx
    have htN : T ≤ N := htW.trans (by exact_mod_cast hNW)
    let G := H/N/J+1
    have hG : 0 < G := Nat.succ_pos _
    have hy : ∀ n ∈ Ioc N (2*N), tops H n < J*G := by
      intro n hn
      have hn' := (mem_Ioc.mp hn).1
      have htop : tops H n ≤ H/N := (Nat.div_le_div_left hn'.le hN).trans
        (Nat.div_le_div_right (Nat.sub_le _ _))
      refine htop.trans_lt ?_
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hJ).mp (Nat.lt_succ_self _)
    have hf : ∀ n ∈ Ioc N (2*N), ∀ m, |a m * b n * g (m*n)| ≤ L := by
      intro n hn m
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
      exact term _ _ _ _ (ha _) (hb n (mem_Ioc.mpr ⟨hNW.trans_lt hl,hr.trans hNH⟩)) (hg _)
    refine (grid W (tops H) G J (Ioc N (2*N)) hG hy
      (fun n m => a m * b n * g (m*n)) L (2*(2*(k:ℝ)+1)*Q) hL hf (fun j _ =>
        slab H W N G k j a b g L T Q hH hNH hN hNW htN hk hL hT hQ (hsmall N hx) ha hb hg h)).trans ?_
    refine add_le_add le_rfl ?_
    rw [show (Ioc N (2*N)).card = N by rw [Nat.card_Ioc]; omega,
      show G-1 = H/N/J by rfl]
    have hsize : N*(H/N/J*J) ≤ H :=
      (Nat.mul_le_mul_left N (Nat.div_mul_le_self _ _)).trans (Nat.mul_div_le _ _)
    have hs : (N:ℝ)*(((H/N/J:ℕ):ℝ)*J) ≤ H := by exact_mod_cast hsize
    rw [le_div_iff₀ (by positivity : 0 < (J:ℝ))]
    calc
      _ = (N:ℝ)*(((H/N/J:ℕ):ℝ)*J) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hL
  · have em : ∀ n ∈ Ioc N (2*N), Ioc W (tops H n) = ∅ := by
      intro n hn
      have hnn := (mem_Ioc.mp hn).1
      have hnpos : 0 < n := by omega
      apply Ioc_eq_empty_of_le
      by_contra! hn'
      exact hx ((Nat.mul_le_mul_left W hnn.le).trans ((prodTop hH hnpos).mp hn'.le).le)
    rw [sum_eq_zero (fun n hn => by rw [em n hn,sum_empty]),abs_zero]
    positivity

lemma bilSum (H W k : ℕ) (a b g : ℕ → ℝ) (hH : 0 < H) (hW : 2 ≤ W)
    (hk : H ≤ 2^k) :
    bil H W a b g =
      ∑ n ∈ Ioc W (W*2^k), ∑ m ∈ Ioc W (tops H n), a m * b n * g (m*n) := by
  have hhi := hk.trans (Nat.le_mul_of_pos_left (2^k) (show 0 < W by omega))
  rw [bil, sum_comm]
  trans ∑ n ∈ Ioc W H, ∑ m ∈ Ioc W (tops H n), a m * b n * g (m*n)
  · refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Ioc.mp hn).1
    have hnp : 0 < n := by omega
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [mem_filter,mem_Ioc,prodTop hH hnp]
    have := Nat.le_mul_of_pos_right m hnp
    omega
  · refine sum_subset (fun n hn => ?_) ?_
    · exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hhi⟩
    intro n hn hn'
    have hl := (mem_Ioc.mp hn).1
    have hge : H < n := lt_of_not_ge fun h => hn' (mem_Ioc.mpr ⟨hl,h⟩)
    have hz : tops H n = 0 := Nat.div_eq_of_lt (by omega)
    simp [hz]

lemma total (H W k J : ℕ) (a b g : ℕ → ℝ) (L T Q : ℝ)
    (hH : 0 < H) (hW : 2 ≤ W) (htW : T ≤ W)
    (hk : H ≤ 2^k) (hJ : 0 < J) (hL : 0 ≤ L) (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hsmall : ∀ N : ℕ, W*N ≤ H → (2*T+1)*(N*L) ≤ Q)
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n ∈ Ioc W H, |b n| ≤ L) (hg : ∀ n, |g n| ≤ 1)
    (h : rect H a g L T Q) :
    |bil H W a b g| ≤ k * (J*(2*(2*(k:ℝ)+1)*Q) + H*L/J) := by
  rw [bilSum H W k a b g hH hW hk]
  exact dyad W k _ _ (fun N hNW => block H W N k J a b g L T Q hH hW hNW htW hk
    hJ hL hT hQ hsmall ha hb hg h)

end BG53.TII
