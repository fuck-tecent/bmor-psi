import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.BoxBounds
import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Slice

namespace LargeBaseDigits
noncomputable section
open Finset Filter Maynard2019PrimesMissingDecimalDigit
open scoped Classical

def bilinear (X lo hi : ℕ) (J : Finset ℕ) (α β : ℕ → ℂ) (a : ℕ) :=
  ‖∑ m ∈ Icc lo hi, ∑ n ∈ J,
    α m * β n * e (-(((a * (m * n) : ℕ) : ℝ) / (X : ℝ)))‖

lemma bilinear_trivial {X lo hi n : ℕ} (h : lo ≤ hi)
    (hprod : (↑(hi-lo+1:ℕ):ℝ)*n ≤ 4*(X:ℝ))
    {J : Finset ℕ} (hj : ∀ j ∈ J, 1 ≤ j ∧ j ≤ n)
    {α β : ℕ → ℂ} (ha : ∀ i ∈ Icc lo hi, ‖α i‖ ≤ 1) (hb : ∀ j ∈ J, ‖β j‖ ≤ 1)
    (a : ℕ) : bilinear X lo hi J α β a ≤ 4*(X:ℝ) := by
  have hJ : J ⊆ Icc 1 n := fun j h' => mem_Icc.mpr (hj j h')
  have hcard : J.card ≤ n := by simpa [Nat.card_Icc] using card_le_card hJ
  have hI : (Icc lo hi).card = hi-lo+1 := by rw [Nat.card_Icc]; omega
  unfold bilinear
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Icc lo hi, ∑ _ ∈ J, (1:ℝ) := by
      apply sum_le_sum
      intro i hi'
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj'
      rw [norm_mul, norm_mul, norm_e, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hi')).trans (hb _ hj')
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,hI,mul_one]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)).trans hprod

lemma sim_convert {X d a : ℕ} {u : ℤ} {N K : ℝ} (hx : 1 ≤ X) (hd : 1 ≤ d)
    (hn : 0 < N) (hk : 0 < K)
    (h : |(a:ℝ)/X - (u:ℝ)/d| ≤ 100 / (N*K*d)) :
    |(d:ℝ)*a-(X:ℝ)*u| ≤ Qbox X N K := by
  have hd' : (0:ℝ) < d := by positivity
  have hX : (0:ℝ) < X := by positivity
  have he : (a:ℝ)/X - (u:ℝ)/d = ((d:ℝ)*a-(X:ℝ)*u)/(X*d) := by field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0:ℝ)<X*d),
    div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  unfold Qbox
  field_simp

lemma sim_slice {q m k A : ℕ} (hr : Ready q m k A) {N K f : ℝ} {E : Finset ℕ}
    (hn : 0 < N) (hk : 0 < K) (hnk : 200 < N*K)
    (hf : 0 ≤ f) (hE : E ⊆ range (q^k))
    (hF : ∀ a ∈ E, f ≤ W q m k a) (hmin : ∀ a ∈ E, minor (q^k) A a) :
    ((Slice.simulApproxPairs (q^k) N K E).card:ℝ)*f^2 ≤
      budget (↑(q^k:ℕ):ℝ) N K (levels (q^k)) A := by
  have hx := hr.xbig
  have h1 : 1 ≤ q^k := by omega
  let X := (↑(q^k:ℕ):ℝ)
  have hX : 0 < X := by unfold X; positivity
  have hQ : 0 < Qbox X N K := by unfold Qbox; positivity
  have hhalf : 2*Qbox X N K ≤ (q:ℝ)^k := by
    rw [← Nat.cast_pow]
    change 2*Qbox X N K ≤ X
    unfold Qbox
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  refine minor_sim_bound hr.fine.coarse hr.mpos hr.mle hQ hhalf hr.denom hf hE hF hmin ?_
  intro p hp
  obtain ⟨he,d,u,v,hd,hu,h2,h3⟩ := mem_filter.mp hp
  obtain ⟨h4,h5⟩ := mem_product.mp he
  exact ⟨h4,h5,d,u,v,hd,hu,sim_convert h1 hd hn hk h2, sim_convert h1 hd hn hk h3⟩

lemma line_slice {q m k A : ℕ} (hr : Ready q m k A) {N K δ f L S : ℝ} {E : Finset ℕ}
    (hn : 1 ≤ N) (hk : 1 ≤ K)
    (hN : ((↑(q^k:ℕ):ℝ))^((9:ℝ)/25) ≤ N)
    (hL : 0 < L) (hp : L*N ≤ 12*(↑(q^k:ℕ):ℝ))
    (hS : low (↑(q^k:ℕ):ℝ) ≤ S)
    (hK : S^2/(4000*(levels (q^k):ℝ)*L*N^2) ≤ K)
    (hδ : N/(↑(q^k:ℕ):ℝ) ≤ δ) (h3 : 3 ≤ δ*N^2*K)
    (hf : 0 ≤ f) (hE : E ⊆ range (q^k)) (hF : ∀ a ∈ E, f ≤ W q m k a) :
    ((lineConcentratedPairs (q^k) N δ K E).card:ℝ)*f^2 ≤
      budget (↑(q^k:ℕ):ℝ) N K (levels (q^k)) A := by
  let X := q^k
  have hx := hr.xbig
  have h1 : 1 ≤ X := by unfold X; omega
  have hX : (1:ℝ) ≤ X := by exact_mod_cast h1
  have hb : (1:ℝ) ≤ levels X := by
    exact_mod_cast (by have := levels_three X; omega : 1 ≤ levels X)
  have hK0 : 0 < K := by linarith
  have hg : Vbox X N K ≤ (X:ℝ)^((1:ℝ)/4) :=
    Vbox_small hb hX hL hn hp hN hS (by simpa only [X, Nat.cast_pow] using hr.grow) hK0 hK
  have hv : 0 ≤ Vbox X N K := by unfold Vbox; positivity
  have hlast := Vbox_budget (A:=A) hX hb hn hN hK0 (by simpa only [X, Nat.cast_pow] using hr.loss)
  apply le_trans _ hlast
  rw [show (X:ℝ)^((33:ℝ)/100) = ((q:ℝ)^k)^((33:ℝ)/100) by rw [show X = q^k from rfl,Nat.cast_pow]]
  refine minor_plane_bound hr.plane hv (by simpa only [X, Nat.cast_pow] using hg) hf hE hF ?_
    (Slice.lineConcentratedPairs_eq_empty_of_lt_one h1 hn hδ hk h3) ?_
  · exact fun p hp' => mem_product.mp (mem_filter.mp hp').1
  · intro p hp'
    obtain ⟨v,M,hv0,hM,hc⟩ := (mem_filter.mp hp').2
    obtain ⟨r,s,t,u,hnz,hr',hs',ht',hu',he⟩ := line_low_height_plane
      (a1 := (p.1:ℤ)) (a2 := (p.2:ℤ)) (Xint := (X:ℤ)) (by simp) hX hn hδ hk h3
      v hv0 M (fun z hz => by simpa [X] using hM z hz) hc
    have hflo (i : ℤ) (hi : |(i:ℝ)| ≤ Vbox X N K) : |i| ≤ (↑⌊Vbox X N K⌋₊:ℤ) := by
      have hh : (↑i.natAbs:ℝ) ≤ Vbox X N K := by simpa using hi
      have he' := Int.ofNat_le.mpr (Nat.le_floor hh)
      rwa [Int.natCast_natAbs] at he'
    exact ⟨r,s,t,u,hflo _ hr',hflo _ hs',hflo _ ht',hflo _ hu',hnz,he⟩

theorem bin_bound {q m k A : ℕ} (hr : Ready q m k A)
    {lo hi n : ℕ} (h : lo ≤ hi)
    (hn1 : ((↑(q^k:ℕ):ℝ))^((9:ℝ)/25) ≤ n)
    (hn2 : (n:ℝ) ≤ ((↑(q^k:ℕ):ℝ))^((42495:ℝ)/100000))
    (hprod : (↑(hi-lo+1:ℕ):ℝ)*n ≤ 4*(↑(q^k:ℕ):ℝ))
    {J : Finset ℕ} (hj : ∀ j ∈ J, 1 ≤ j ∧ j ≤ n)
    {α β : ℕ → ℂ} (ha : ∀ i ∈ Icc lo hi, ‖α i‖ ≤ 1) (hb : ∀ j ∈ J, ‖β j‖ ≤ 1)
    {E : Finset ℕ} (hE : E ⊆ range (q^k)) (hmin : ∀ a ∈ E, minor (q^k) A a) :
    LevelBound (q^k) A (bilinear (q^k) lo hi J α β) (W q m k) E := by
  intro T hT hne f t hf ht hF hS
  let X := q^k
  let L := (↑(hi-lo+1:ℕ):ℝ)
  let N := 3*(n:ℝ)
  let B := (levels X:ℝ)
  have hX : (1:ℝ) ≤ X := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 4) hr.xbig)
  have hx1 : 1 ≤ X := by exact_mod_cast hX
  have hB : 1 ≤ B := by
    unfold B
    exact_mod_cast (le_trans (by decide : 1 ≤ 3) (levels_three X))
  have hL : 0 < L := by unfold L; positivity
  have hn4 : (4:ℝ) ≤ n := by
    apply le_trans _ hn1
    simpa only [Nat.cast_pow] using hr.nbig
  have hN : 1 ≤ N := by unfold N; linarith
  have hNlo : (X:ℝ)^((9:ℝ)/25) ≤ N := hn1.trans (by unfold N; linarith)
  have hNhi : N ≤ 3*(X:ℝ)^((42495:ℝ)/100000) :=
    mul_le_mul_of_nonneg_left hn2 (by norm_num)
  have hbox : L*N ≤ 12*X := by unfold L N X; linarith
  have hp : 0 < low (X:ℝ) := by unfold low; positivity
  have hbig : 120000000*B ≤ (X:ℝ)^((3:ℝ)/100000) := by
    simpa only [B,X,Nat.cast_pow] using hr.grow
  obtain ⟨h800,hbase⟩ := slice_baseline hB hX hL hN hbox hNlo hNhi ht hbig
  have hsub := hT.trans hE
  obtain ⟨δ,K,_,_,hδ,_,hK,hk,hnk,h3,hslice⟩ :=
    Slice.slice_bad_K_exists (levels_three X) hx1 (levels_big X) h
      (by exact_mod_cast hn4 : 4 ≤ n) hprod T J hsub hne hj α β ha hb
      (hp.trans_le ht) hS h800 hbase
  have hK1 : 1 ≤ K := by linarith
  have hN0 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have he1 := line_slice hr hN hK1 hNlo hL hbox ht hK hδ h3 hf.le hsub hF
  have he2 := sim_slice hr hN0 hK0 hnk hf.le hsub hF (fun a h' => hmin a (hT h'))
  refine budget_close (A:=A) (by linarith : (0:ℝ)<X) hL hN0 (by linarith : 0<B) hK0 hbox ?_
  exact (mul_le_mul_of_nonneg_right hslice (sq_nonneg f)).trans
    (by rw [add_mul,two_mul]; exact add_le_add he1 he2)

-- The minor arc estimate is uniform in the box, the frequency set and the
-- bounded coefficients. The major cut grows as a power of the bit length.
theorem minor_box :
    ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q →
    ∀ A : ℕ, ∀ᶠ k : ℕ in atTop,
      let X := q^k
      ∀ lo hi n : ℕ, lo ≤ hi →
      (X:ℝ)^((9:ℝ)/25) ≤ n →
      (n:ℝ) ≤ (X:ℝ)^((42495:ℝ)/100000) →
      (↑(hi-lo+1:ℕ):ℝ)*n ≤ 4*(X:ℝ) →
      ∀ J : Finset ℕ, (∀ j ∈ J, 1 ≤ j ∧ j ≤ n) →
      ∀ α β : ℕ → ℂ, (∀ i ∈ Icc lo hi, ‖α i‖ ≤ 1) → (∀ j ∈ J, ‖β j‖ ≤ 1) →
      ∀ E : Finset ℕ, E ⊆ range X → (∀ a ∈ E, minor X A a) →
      (∑ a ∈ E, W q m k a * bilinear X lo hi J α β a) ≤
        (X:ℝ)/(levels X:ℝ)^A := by
  obtain ⟨q₀,h16,hq₀⟩ := fine_exists
  refine ⟨q₀,h16,?_⟩
  intro q m hq hm hmq A
  obtain ⟨hf,hp⟩ := hq₀ q m hq hm hmq
  filter_upwards [eventually_ready hf hp hmq A] with k hr
  intro X lo hi n h hn1 hn2 hprod J hj α β ha hb E hE hmin
  exact total_bound hr hE (bin_bound hr h hn1 hn2 hprod hj ha hb hE hmin)
    (fun _ => norm_nonneg _) (bilinear_trivial h hprod hj ha hb)

end
end LargeBaseDigits
