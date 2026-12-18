import Mathlib
import Main
import Conjectures.Cuts.Refuted7a1545e802587f6f53de3e5
import Conjectures.Goldbach.BwShortPrimeGrhApprox
import Conjectures.Goldbach.DynThinWindowExceptions
import Conjectures.Goldbach.BlueLinnikShortLargeValueEnergy

section

open Filter Finset

namespace Gn

noncomputable def theta (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  unfold theta
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

def Translate : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ x : ℕ in atTop, ∀ (S : Finset ℤ) (b : ℤ),
    (S.card : ℝ) * Real.log x ≤ K * (x : ℝ) →
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (x : ℝ) ∧
      ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ Real.exp (x : ℝ) ∧
        (p : ℤ) ∣ b + (primorial x : ℤ) * (t : ℤ) + s

def Short : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, (k ^ 3) * E.card ≤ 3 * 2 ^ k ∧
    ∀ m : ℕ, 2 ^ k + 2 * k ^ 200 ≤ m → m ≤ 2 * 2 ^ k → Even m → m ∉ E →
    (∑ p ∈ Ioc (m-2*k^200) (m-k^200), theta p) ≤ 2*(k:ℝ)^200 ∧
    (k:ℝ)^200 / 4 ≤ ∑ p ∈ Ioc (m-2*k^200) (m-k^200), theta p * theta (m-p)

end Gn

end

section

open Filter Finset
open OMA32Rad
namespace Gn

def width (x : ℕ) : ℕ := 2 ^ (8*x)

theorem width_tends : Tendsto width atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)).comp
  exact tendsto_atTop_mono (f := id) (fun x => by change x ≤ 8*x; omega) tendsto_id

lemma log_width (x : ℕ) : Real.log (width x) ≤ 8 * (x : ℝ) := by
  unfold width
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma width_lower {x : ℕ} (hx : 2 ≤ x) :
    Real.exp (x : ℝ) < width x ∧
    1 + (primorial x : ℝ) + (primorial x : ℝ) * Real.exp (x : ℝ) < width x := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 := Real.add_one_le_exp (x : ℝ)
  have h3 : 1 ≤ Real.exp (3 * x) := Real.one_le_exp (by positivity)
  have h4 : Real.exp (4 * x) < width x := by
    rw [← Real.log_lt_log_iff (Real.exp_pos _) (by unfold width; positivity),
      Real.log_exp, width, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9]
  refine ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) h4, ?_⟩
  have h2 : (primorial x : ℝ) ≤ Real.exp (3 * x) :=
    (primorial_le_exp_two_mul x).trans (Real.exp_le_exp.mpr (by linarith))
  have hp : (primorial x : ℝ) * Real.exp (x : ℝ) ≤ Real.exp (3 * x) := by
    apply (mul_le_mul_of_nonneg_right (primorial_le_exp_two_mul x) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact le_of_eq (by ring_nf)
  apply lt_of_le_of_lt _ h4
  rw [show (4:ℝ) * x = 3 * x + x by ring, Real.exp_add]
  nlinarith

lemma residue_obstruction {x : ℕ} (hx : 2 ≤ x) {K : ℝ}
    (ht : ∀ (S : Finset ℤ) (b : ℤ), (S.card : ℝ) * Real.log x ≤ K * (x : ℝ) →
      ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (x : ℝ) ∧
        ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ Real.exp (x : ℝ) ∧
          (p : ℤ) ∣ b + (primorial x : ℤ) * (t : ℤ) + s)
    (R : Finset ℤ)
    (hR : (R.card : ℝ) * ((primorial x).totient / (primorial x : ℝ)) * Real.log x ≤ K * x) :
    ∃ r t : ℕ, r < primorial x ∧ (t : ℝ) ≤ Real.exp (x : ℝ) ∧
      ∀ s ∈ R, ∃ p : ℕ, p.Prime ∧ p < width x ∧
        (p : ℤ) ∣ (r : ℤ) + (primorial x : ℤ) * (t : ℤ) + s := by
  let Q := primorial x
  have hQ : 0 < Q := primorial_pos _
  obtain ⟨r, hr, hcard⟩ := exists_good_residue Q hQ R
  let S := R.filter fun s => Nat.Coprime (((r : ℤ) + s) % (Q : ℤ)).toNat Q
  have hcount : (S.card : ℝ) ≤ R.card * (Q.totient / (Q : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hcard
  obtain ⟨t, _, ht', ha⟩ := ht S r
    ((mul_le_mul_of_nonneg_right hcount (Real.log_natCast_nonneg _)).trans hR)
  refine ⟨r, t, hr, ht', fun s hs => ?_⟩
  by_cases hc : Nat.Coprime (((r : ℤ) + s) % (Q : ℤ)).toNat Q
  · obtain ⟨p, hp, hl, hd⟩ := ha s (mem_filter.mpr ⟨hs,hc⟩)
    exact ⟨p, hp, by exact_mod_cast hl.trans_lt (width_lower hx).1, hd⟩
  rw [coprime_emod_iff_no_prime_dvd _ hQ] at hc
  push Not at hc
  obtain ⟨p,hp,hpq,hd⟩ := hc
  have hp' : (p : ℝ) ≤ Real.exp (x : ℝ) := by
    have hp₁ : (p : ℝ) ≤ x := by exact_mod_cast prime_le_of_dvd_primorial hp hpq
    linarith [Real.add_one_le_exp (x : ℝ)]
  refine ⟨p,hp,by exact_mod_cast hp'.trans_lt (width_lower hx).1,?_⟩
  rw [add_right_comm]
  exact dvd_add hd (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpq) _)

theorem integral_lower (tr : Translate) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ) (D : Finset ℕ), (∀ p ∈ D, p < n) →
      (D.card : ℝ) ≤ C * x →
      ∃ i ∈ range (width x), ∀ p ∈ D, ¬ (n + 2*i - p).Prime := by
  obtain ⟨M, hM, N, hN, hratio⟩ := mertens_totient_upper
  filter_upwards [eventually_ge_atTop N, tr (2*C*M) (by positivity)] with x hx ht
  intro n D hD hcard
  have hx₂ := hN.trans hx
  let k := width x
  let u : ℕ → ℤ := fun p => (n:ℤ) + k - p
  let R := D.image u ∪ D.image (fun p => u p + 1)
  have hR : (R.card : ℝ) ≤ 2 * (C * x) := by
    have h : R.card ≤ D.card + D.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have h' : (R.card : ℝ) ≤ D.card + (D.card : ℝ) := by exact_mod_cast h
    linarith
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx₂)
  have hbound : (R.card : ℝ) * ((primorial x).totient / (primorial x : ℝ)) *
      Real.log x ≤ 2*C*M*x := by
    calc
      _ ≤ 2 * (C * x) * (M / Real.log x) * Real.log x := by
        have := hratio x hx
        gcongr
      _ = _ := by field_simp
  obtain ⟨r,t,hr,hte,hhit⟩ := residue_obstruction hx₂ ht R hbound
  let v := k + r + primorial x * t
  let e := v % 2
  have he : e ≤ 1 := by unfold e; omega
  have hfit : 1 + r + primorial x * t < k := by
    have hr' : (r : ℝ) ≤ primorial x := by exact_mod_cast hr.le
    have h : (1:ℝ) + r + primorial x * (t:ℝ) < width x :=
      lt_of_le_of_lt (add_le_add (add_le_add le_rfl hr')
        (mul_le_mul_of_nonneg_left hte (by positivity))) (width_lower hx₂).2
    exact_mod_cast h
  have hve : Even (v+e) := Nat.even_iff.mpr (by unfold e; omega)
  obtain ⟨i,hi⟩ := hve
  have hv : 2*i = k + r + primorial x * t + e := by change 2*i = v + e; omega
  refine ⟨i, mem_range.mpr (show i < k by omega), fun p hp hprime => ?_⟩
  have hs : u p + (e : ℤ) ∈ R := by
    rcases show e = 0 ∨ e = 1 by omega with he'|he'
    · simp only [he',Nat.cast_zero,add_zero]
      exact mem_union_left _ (mem_image_of_mem u hp)
    · simp only [he',Nat.cast_one]
      exact mem_union_right _ (mem_image_of_mem (fun p => u p + 1) hp)
  obtain ⟨q,hq,hq',hd⟩ := hhit _ hs
  have hp' := hD p hp
  have heq : (↑(n+2*i-p) : ℤ) = r + (primorial x : ℤ) * t + (u p + (e:ℤ)) := by
    rw [Nat.cast_sub (by omega), hv]
    unfold u
    push_cast
    ring
  rw [← heq] at hd
  have hu : q < n+2*i-p := by change q < k at hq'; omega
  rcases hprime.eq_one_or_self_of_dvd q (Int.ofNat_dvd.mp hd) with h|h
  · exact hq.ne_one h
  · exact hu.ne h


theorem eventually_exponential (d c : ℕ) :
    ∀ᶠ k : ℕ in atTop, c * k ^ d < 2 ^ k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)).const_mul (c:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with k hk
  rw [← mul_div_assoc,div_lt_one (by positivity)] at hk
  exact_mod_cast hk

lemma choose_start {k X H : ℕ} (hk : 10 ≤ k) (hX : 8*H < X)
    (hH : 2*k ≤ H) (he : Even X) {E : Finset ℕ} (hE : k ^ 3 * E.card ≤ 3 * X) :
    ∃ n : ℕ, Even n ∧ X + 2*H ≤ n ∧ n + 2*k < 2*X ∧
      ∀ i ≤ k, n + 2*i ∉ E := by
  let F := (range (k+1)).biUnion fun i => E.image fun m => (m-X-2*H)/2-i
  have hcard : F.card ≤ (k+1)*E.card := by
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := range (k+1)) (g := fun _ => E.card)
      (f := fun i => (E.image fun m => (m-X-2*H)/2-i).card)
      (fun i _ => card_image_le))
  have hpow : 24*(k+1) ≤ k^3 := by
    have hsq : 100 ≤ k^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right k hsq]
  have hnum := (Nat.mul_le_mul_right E.card hpow).trans hE
  rw [mul_assoc] at hnum
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < (range (X/4)).card by rw [card_range]; omega)
  have hj₁ := mem_range.mp hj
  refine ⟨X + 2*H + 2*j,(he.add (even_two_mul H)).add (even_two_mul j),by omega,by omega,?_⟩
  intro i hi hm
  apply hj'
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨_,hm,by omega⟩⟩

def labels (n : ℕ) := (Ico 5 n).filter Nat.Prime

def hits (n i : ℕ) := (labels n).filter fun p => (n+2*i-p).Prime

def win (m H : ℕ) := Ioc (m-2*H) (m-H)

lemma common_window {n H k i : ℕ} (hH : 2*k < H) (hi : i ≤ k) :
    win (n+2*i) H ⊆ win n H ∪ win (n+2*k) H := by
  intro p hp
  simp only [win,mem_Ioc,mem_union] at hp ⊢
  omega

lemma window_sum {n H k : ℕ} {T : ℝ}
    (h₁ : (∑ p ∈ win n H, theta p) ≤ 2*T)
    (h₂ : (∑ p ∈ win (n+2*k) H, theta p) ≤ 2*T) :
    (∑ p ∈ win n H ∪ win (n+2*k) H, theta p) ≤ 4*T := by
  have h₃ := sum_union_inter (s₁ := win n H) (s₂ := win (n+2*k) H) (f := theta)
  have h₄ : 0 ≤ ∑ p ∈ win n H ∩ win (n+2*k) H, theta p :=
    sum_nonneg (fun p _ => theta_nonneg p)
  linarith

lemma row_le {n H k i : ℕ} (hH : 2*k < H) (hn : 5+2*H ≤ n) (hi : i < k) :
    (∑ p ∈ win (n+2*i) H, theta p * theta (n+2*i-p)) ≤
    ∑ p ∈ win n H ∪ win (n+2*k) H,
      theta p * (if p ∈ hits n i then Real.log (2*(H:ℝ)) else 0) := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (common_window hH hi.le)
    (fun p _ _ => mul_nonneg (theta_nonneg p) (by
      split
      · have : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
        exact Real.log_nonneg (by linarith)
      · exact le_rfl)))
  refine sum_le_sum fun p hp => ?_
  have hp₁ := mem_Ioc.mp hp
  by_cases hpr : p.Prime
  · have hp₂ : p ∈ labels n := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hpr⟩
    apply mul_le_mul_of_nonneg_left _ (theta_nonneg p)
    simp only [hits, mem_filter,hp₂,true_and,theta]
    split
    · apply Real.log_le_log (by exact_mod_cast (show 0 < n+2*i-p by omega))
      exact_mod_cast (show n+2*i-p ≤ 2*H by omega)
    · exact le_rfl
  · simp [theta,hpr]

theorem dual_bound {n H k : ℕ} (hH : 2*k < H) (hn : 5+2*H ≤ n)
    (hgood : ∀ i ≤ k, (∑ p ∈ win (n+2*i) H, theta p) ≤ 2*(H:ℝ) ∧
          (H:ℝ) / 4 ≤ ∑ p ∈ win (n+2*i) H, theta p * theta (n+2*i-p))
    (w : ℕ → ℝ) (hw : ∀ i ∈ range k, 0 ≤ w i)
    (hc : ∀ p ∈ labels n, (∑ i ∈ range k, if p ∈ hits n i then w i else 0) ≤ 1) :
    (∑ i ∈ range k, w i) ≤ 16 * Real.log (2*(H:ℝ)) := by
  let W := win n H ∪ win (n+2*k) H
  let L := Real.log (2*(H:ℝ))
  have hH₀ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have htot : (∑ p ∈ W, theta p) ≤ 4*(H:ℝ) :=
    window_sum (by simpa using (hgood 0 (by omega)).1) (hgood k le_rfl).1
  have hcol (p : ℕ) : (∑ i ∈ range k, if p ∈ hits n i then w i else 0) ≤ 1 := by
    by_cases hp : p ∈ labels n
    · exact hc p hp
    · simp [hits,hp]
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ) / 4 by linarith)
  calc
    _ = ∑ i ∈ range k, w i * ((H:ℝ) / 4) := sum_mul ..
    _ ≤ ∑ i ∈ range k, w i * (∑ p ∈ W, theta p * (if p ∈ hits n i then L else 0)) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        ((hgood i (mem_range.mp hi).le).2.trans (row_le hH hn (mem_range.mp hi))) (hw i hi)
    _ = ∑ p ∈ W, theta p * L * (∑ i ∈ range k, if p ∈ hits n i then w i else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
      split <;> ring
    _ ≤ ∑ p ∈ W, theta p * L := sum_le_sum fun p _ =>
        mul_le_of_le_one_right (mul_nonneg (theta_nonneg _) hL) (hcol p)
    _ = (∑ p ∈ W, theta p) * L := (sum_mul ..).symm
    _ ≤ 4 * (H:ℝ) * L := mul_le_mul_of_nonneg_right htot hL
    _ = _ := by dsimp [L]; ring

def Claim : Prop :=
  ∀ n : ℕ, 65536 ≤ n → Even n →
    let k := Nat.log 2 n
    ∃ D : Finset ℕ, D ⊆ labels n ∧ (∀ i ∈ range k, (hits n i ∩ D).Nonempty) ∧
      ∃ w : ℕ → ℝ, (∀ i ∈ range k, 0 ≤ w i) ∧
        (∀ p ∈ labels n, (∑ i ∈ range k, if p ∈ hits n i then w i else 0) ≤ 1) ∧
        (D.card : ℝ) ≤ 2 * ∑ i ∈ range k, w i

theorem refute (tr : Translate) (sh : Short) : ¬ Claim := by
  intro h
  obtain ⟨x,hx,hi,hk,he,hs⟩ := ((eventually_ge_atTop 2).and
    ((integral_lower tr 52000 (by norm_num)).and (width_tends.eventually
      ((eventually_ge_atTop 16).and ((eventually_exponential 200 8).and sh))))).exists
  let k := width x
  let H := k^200
  let X := 2^k
  change 16 ≤ k at hk
  change 8*H < X at he
  have hX : 65536 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hev : Even X := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega : k ≠ 0)
  have hH : 2*k < H := by
    have h₂ : k^2 ≤ H := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 200)
    nlinarith
  obtain ⟨E,hE,hgood⟩ := hs
  obtain ⟨n,hn,hn₁,hn₂,hne⟩ := choose_start (k := k) (by omega) he hH.le hev hE
  have hn₀ : 65536 ≤ n := by omega
  have hlog : Nat.log 2 n = k := Nat.log_eq_of_pow_le_of_lt_pow
    (by change X ≤ n; omega) (by rw [pow_succ]; change n < X*2; omega)
  have hc := h n hn₀ hn
  dsimp only at hc
  rw [hlog] at hc
  obtain ⟨D,hD,hr,w,hw,hw',hd⟩ := hc
  have hu := dual_bound (n := n) hH (by omega)
    (fun i hi' => by
      have h₁ : X + 2*H ≤ n+2*i := by omega
      have h₂ : n+2*i ≤ 2*X := by omega
      have hg := hgood _ h₁ h₂ (hn.add (even_two_mul _)) (hne i hi')
      simpa only [win,H,Nat.cast_pow] using hg) w hw hw'
  have hl : Real.log (2*(H:ℝ)) ≤ 1601 * x := by
    have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
    rw [Real.log_mul (by norm_num) (by unfold H; positivity),show H = k ^ 200 from rfl,
      Nat.cast_pow,Real.log_pow]
    have hkw : Real.log k ≤ 8 * (x:ℝ) := log_width x
    norm_num
    linarith [Real.log_two_lt_d9]
  obtain ⟨i,hi',hbad⟩ := hi n D (fun p hp => (mem_Ico.mp (mem_filter.mp (hD hp)).1).2)
    (by linarith [Nat.cast_nonneg (α := ℝ) x])
  obtain ⟨p,hp⟩ := hr i hi'
  obtain ⟨hp',hp''⟩ := mem_inter.mp hp
  exact hbad p hp'' (mem_filter.mp hp').2

end Gn

end

section

/-!
The long prime sum has cutoff 2 X while the short one lives in [H,2 H).
A single Farey approximation at scale H (independent of X) suffices for
the short factor. The retained denominators are much smaller than the
Dirichlet cutoff, so even the sum of all the off-center terms is small.
-/

open Finset Filter Real
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc

namespace Gn
namespace ShortFourier
open BWA BWA.Farey
noncomputable section

def fractions (D : ℕ) : Finset Point := (Icc 1 D).sigma R

def wave (I : Finset ℕ) (x : ℝ) (p : Point) : ℂ :=
  model I p.1 (angle x p)

theorem mem_fractions {D : ℕ} {p : Point} :
    p ∈ fractions D ↔ (1 ≤ p.1 ∧ p.1 ≤ D) ∧ p.2 ∈ R p.1 := by
  simp only [fractions, mem_sigma, mem_Icc]

theorem fractions_card (D : ℕ) : (fractions D).card ≤ D^2 := by
  rw [fractions, card_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 D, D := by
      refine sum_le_sum fun q hq => ?_
      exact (card_filter_le ..).trans (by simpa using (mem_Icc.mp hq).2)
    _ = _ := by simp [sq]

theorem wave_at (I : Finset ℕ) {q a : ℕ} {x β : ℝ} {j : ℤ}
    (he : x = (a:ℝ)/q + β + j) :
    wave I x ⟨q,a⟩ = model I q β := by
  have hv : angle x ⟨q,a⟩ = β + j := by
    dsimp [angle]
    linarith
  rw [wave, hv, model_shift]

theorem wave_bound {Y : ℝ} (f : Frame 4 Y Y)
    {I : Finset ℕ} (hi : OK 4 Y Y I)
    {x : ℝ} {q a : ℕ} (hq : (q:ℝ) ≤ Y / √Y) (har : a ∈ R q)
    {β : ℝ} {j : ℤ} (he : x = (a:ℝ)/q + β + j)
    (hs : |β| * q * (Y / √Y) ≤ 1)
    {p : Point} (hp : p ∈ W Y) (hne : p ≠ ⟨q,a⟩) :
    ‖wave I x p‖ ≤ cap 4 Y * √Y := by
  rw [show wave I x p = model I p.1 (res x p) from wave_at I (res_eq x p)]
  by_cases h : close 4 Y x p
  · exact near_bound f hp (near_large f hp h hq har he hs hne) hi
  · exact far_bound f hp h hi

theorem waves_tail {Y : ℝ} (f : Frame 4 Y Y)
    {I : Finset ℕ} (hi : OK 4 Y Y I)
    {D : ℕ} (hD : D ≤ Q Y)
    {x : ℝ} {q a : ℕ} (hq : (q:ℝ) ≤ Y / √Y) (har : a ∈ R q)
    {β : ℝ} {j : ℤ} (he : x = (a:ℝ)/q + β + j)
    (hs : |β| * q * (Y / √Y) ≤ 1) :
    ‖∑ p ∈ (fractions D).erase ⟨q,a⟩, wave I x p‖ ≤
      (D:ℝ)^2 * (cap 4 Y * √Y) := by
  have hL : 0 ≤ log Y := by linarith only [f.lo]
  have ht : 0 ≤ cap 4 Y * √Y := by unfold cap; positivity
  have hcard := (card_le_card (erase_subset (⟨q,a⟩ : Point) (fractions D))).trans
    (fractions_card D)
  calc
    _ ≤ ∑ _p ∈ (fractions D).erase (⟨q,a⟩ : Point), cap 4 Y * √Y := by
      apply (norm_sum_le ..).trans
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hp
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_fractions.mp hm
      exact wave_bound f hi hq har he hs (memW.mpr ⟨⟨h1,h2.trans hD⟩,h3⟩) hne
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht

theorem omitted_wave {Y : ℝ} (f : Frame 4 Y Y)
    {I : Finset ℕ} (hi : OK 4 Y Y I)
    {D : ℕ} (hD : 1 ≤ D)
    {q : ℕ} (hq : (q:ℝ) ≤ Y / √Y) (hd : D < q) (β : ℝ) :
    ‖model I q β‖ ≤ 32 * log Y * Y / D := by
  have hY := f.xp
  have hpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have hb := f.c_bound' (hD.trans hd.le) (hq.trans f.uh)
  rw [model, norm_mul, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ hpos]
  calc
    _ ≤ |c q| * (4 * Y) * q := by
      gcongr
      exact v_le hi _
    _ = (|c q| * q) * (4 * Y) := by ring
    _ ≤ (8 * log Y) * (4 * Y) := by gcongr
    _ = _ := by ring

theorem waves_error {Y : ℝ} (f : Frame 4 Y Y)
    {I : Finset ℕ} (hi : OK 4 Y Y I)
    {D : ℕ} (hpos : 1 ≤ D) (hD : D ≤ Q Y)
    {x : ℝ} {q a : ℕ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ Y / √Y) (har : a ∈ R q)
    {β : ℝ} {j : ℤ} (he : x = (a:ℝ)/q + β + j)
    (hs : |β| * q * (Y / √Y) ≤ 1) :
    ‖model I q β - ∑ p ∈ fractions D, wave I x p‖ ≤
      32 * log Y * Y / D + (D:ℝ)^2 * (cap 4 Y * √Y) := by
  have ht := waves_tail f hi hD hq har he hs
  by_cases h : q ≤ D
  · have hin : (⟨q,a⟩ : Point) ∈ fractions D := mem_fractions.mpr ⟨⟨hp,h⟩,har⟩
    rw [← add_sum_erase _ _ hin, wave_at I he, sub_add_cancel_left, norm_neg]
    have hL : 0 ≤ log Y := by linarith only [f.lo]
    have hy := f.xp
    exact ht.trans (le_add_of_nonneg_left (by positivity))
  · have hout : (⟨q,a⟩ : Point) ∉ fractions D := fun hh => h (mem_fractions.mp hh).1.2
    rw [erase_eq_of_notMem hout] at ht
    exact (norm_sub_le ..).trans (add_le_add (omitted_wave f hi hpos hq (lt_of_not_ge h) β) ht)

theorem approximation {Y K : ℝ} (f : Frame 4 Y Y)
    {I : Finset ℕ} (hi : OK 4 Y Y I)
    {D : ℕ} (hpos : 1 ≤ D) (hD : D ≤ Q Y)
    (ha : Approx 4 K) (x : ℝ) :
    ‖P I x - ∑ p ∈ fractions D, wave I x p‖ ≤
      √(4 * K ^ 2 * log Y ^ 6 * Y * √Y) +
      (32 * log Y * Y / D + (D:ℝ)^2 * (cap 4 Y * √Y)) := by
  obtain ⟨q,a,hp,hq,har,β,j,he,hb,hs⟩ := approximate x _ f.uo
  have h1 : ‖P I x - model I q β‖ ≤ err K Y Y q β := by
    rw [he, p_shift]
    exact ha Y Y f.hx f.hs f.hh I hi q a hp hq (mem_filter.mp har).2 β (by linarith)
  have h2 := (le_sqrt_of_sq_le (err_sq f K (Nat.cast_nonneg _) hq hs))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (model I q β) _).trans
    (add_le_add (h1.trans h2) (waves_error f hi hpos hD hp hq har he hs))

open ThinWindowModel ThinWindowMinor
open scoped ComplexConjugate

theorem unitMean_eq_c {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    unitMean q a = (c q:ℂ) := by
  have hr : ram q 1 = ((ArithmeticFunction.moebius q : ℤ):ℂ) := by
    have hm := GoldbachDensity.coprime_ramanujan_eq_moebius hq (Nat.coprime_one_left q)
    have hr' : conj (ram q 1) = ram q 1 := by
      apply Complex.ext <;> simp [ram_im_zero]
    rw [← hr', ← hm, ram, map_sum]
    apply sum_congr rfl
    intro a ha'
    rw [← ThinWindowModel.phase_conj]
    unfold phase GoldbachDensity.rationalPhase
    congr 1
    push_cast
    ring
  rw [unitMean_eq_ram ha, hr, c]
  push_cast
  rfl

theorem numerators_eq {q : ℕ} (hq : 1 < q) : R q = units q := by
  ext a
  simp only [R, units, mem_filter, mem_Icc, mem_range]
  have h0 : a.Coprime q → a ≠ 0 := by
    rintro h rfl
    have := (Nat.coprime_zero_left q).mp h
    omega
  have h1 : a.Coprime q → a ≠ q := by
    rintro h rfl
    have := (Nat.coprime_self a).mp h
    omega
  grind

theorem waves_poly (I : Finset ℕ) (x : ℝ) (D : ℕ) :
    poly I (realWeight D) x = ∑ p ∈ fractions D, wave I x p := by
  change transform I (realWeight D) x = _
  rw [transform_weight, fractions, sum_sigma]
  apply sum_congr rfl
  intro q hq
  have hp := (mem_Icc.mp hq).1
  by_cases h : q = 1
  · subst q
    have hu : units 1 = {0} := by simp [units]
    have hr : R 1 = {1} := by simp [R]
    rw [hu,hr,sum_singleton,sum_singleton,unitMean_eq_c hp (by decide)]
    have hh : V I (x - 1) = V I x := by
      simpa [sub_eq_add_neg] using v_shift I x (-1)
    change (c 1 : ℂ) * V I (x-(0:ℕ)/(1:ℕ)) = (c 1 : ℂ) * V I (x-(1:ℕ)/(1:ℕ))
    simp [hh]
  · rw [numerators_eq (by omega : 1 < q)]
    apply sum_congr rfl
    intro a ha
    rw [unitMean_eq_c hp (mem_filter.mp ha).2]
    rfl

theorem prime_poly (I : Finset ℕ) (x : ℝ) : poly I theta x = P I x := by
  rw [BWA.Block.primeExpand]
  rfl

theorem cutoff_size {k : ℕ} (hk : 1 ≤ k) :
    k ^ 12 ≤ Q ((k:ℝ)^200) := by
  apply Nat.le_floor
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      show (↑(200:ℕ):ℝ) * (1/4) = ↑(50:ℕ) by norm_num, Real.rpow_natCast]
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast hk) (by decide)

theorem rough_cost {u K : ℝ} (hu : 200 ≤ u) (hp : 1 ≤ K) (hk : K ≤ u) :
    √(4 * K ^ 2 * log (u^200) ^ 6 * u^200 * √(u^200)) +
      (32 * log (u^200) * u^200 / u^12 + (u^12)^2 * (cap 4 (u^200) * √(u^200))) ≤
      u^192 := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hs : √(u^200) = u^100 := by
    rw [show u^200 = (u^100)^2 by ring, Real.sqrt_sq (by positivity)]
  have hl : log (u^200) ≤ u^2 := by
    rw [Real.log_pow]
    calc
      _ ≤ u * u := mul_le_mul (by simpa using hu) (Real.log_le_self hu0.le)
        (Real.log_nonneg hu1) hu0.le
      _ = _ := by ring
  have h0 := Real.log_nonneg (one_le_pow₀ (n := 200) hu1)
  have h4 : (4:ℝ) ≤ u^2 := by nlinarith
  have ht : (32:ℝ) ≤ u := by linarith
  have ht' : (16:ℝ)*4 ≤ u := by linarith
  rw [hs, cap]
  calc
    _ ≤ √(u^2 * u^2 * (u^2)^6 * u^200 * u^100) +
      (u * u^2 * u^200 / u^12 + (u^12)^2 * (u * u^2 * u^100)) := by
        gcongr
    _ = u^158 + (u^191 + u^127) := by
      rw [show u^2 * u^2 * (u^2)^6 * u^200 * u^100 = (u^158)^2 by ring,
        Real.sqrt_sq (by positivity)]
      field_simp
    _ ≤ u^191 + (u^191 + u^191) := by gcongr <;> norm_num
    _ ≤ u^192 := by
      rw [show u^192 = u^191 * u by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ u by linarith)
        (by positivity : 0 ≤ u^191)]

theorem prime_approx :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ,
      ‖poly (Ico (k^200) (2*k^200)) theta x -
        poly (Ico (k^200) (2*k^200)) (realWeight (k^12)) x‖ ≤ (k:ℝ)^192 := by
  obtain ⟨K,hK,ha⟩ := getApprox LFunction_eq_zero_re 4 le_rfl
  filter_upwards [eventually_ge_atTop 200,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop K] with k hk hKk x
  let H := k^200
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hH : 200 ≤ H := hk.trans (Nat.le_self_pow (by decide : 200 ≠ 0) _)
  have hH' : 200 ≤ (k:ℝ)^200 := by exact_mod_cast hH
  have f : Frame 4 ((k:ℝ)^200) ((k:ℝ)^200) :=
    ⟨le_rfl, by linarith, by linarith, Real.sqrt_le_iff.mpr
      ⟨by positivity, le_self_pow₀ (by linarith) (by decide)⟩, by linarith⟩
  have hi : OK 4 ((k:ℝ)^200) ((k:ℝ)^200) (Ico H (2*H)) := by
    refine ⟨H,2*H-1,?_,by omega,by omega,?_,?_⟩
    · ext a
      simp only [mem_Ico,mem_Icc]
      omega
    · exact_mod_cast (show 2*H-1 ≤ 4*H by omega)
    · rw [Nat.card_Ico]
      exact_mod_cast (show 2*H-H ≤ 4*H by omega)
  rw [prime_poly,waves_poly]
  apply (approximation f hi (one_le_pow₀ (by omega : 1 ≤ k)) (cutoff_size (by omega)) ha x).trans
  rw [Nat.cast_pow]
  exact rough_cost hk' hK hKk

theorem model_reflect {H m : ℕ} (hm : 2*H ≤ m) (u : ℕ → ℝ) :
    modelMass (Ico H (2*H)) u m =
      ∑ p ∈ Ioc (m-2*H) (m-H), theta p * u (m-p) := by
  unfold modelMass
  apply sum_bij (fun n _ => m-n)
  · intro n hn
    simp only [mem_filter, mem_Ico] at hn
    rw [mem_Ioc]
    omega
  · intro i hi j hj he
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    omega
  · intro p hp
    have h := mem_Ioc.mp hp
    refine ⟨m-p,?_,by omega⟩
    simp only [mem_filter, mem_Ico]
    omega
  · intro n hn
    rw [Nat.sub_sub_self (mem_filter.mp hn).2, mul_comm]
    rfl

theorem model_linear (I : Finset ℕ) (m : ℕ) (u v : ℕ → ℝ) :
    modelMass I (fun a => u a - v a) m = modelMass I u m - modelMass I v m := by
  simp only [modelMass, sub_mul, sum_sub_distrib]

theorem poly_linear (I : Finset ℕ) (x : ℝ) (u v : ℕ → ℝ) :
    poly I (fun a => u a - v a) x = poly I u x - poly I v x := by
  simp only [poly, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem mass_energy {X : ℕ} (I F : Finset ℕ) (u : ℕ → ℝ)
    (hF : ∀ n ∈ F, n ≤ 2*X) (T : ℝ) (hT : ∀ t : ℝ, ‖poly I u t‖ ≤ T) :
    (∑ n ∈ F, modelMass I u n ^ 2) ≤
    T ^ 2 * (log (2*X:ℕ) * (log 4 * (2*X:ℕ))) := by
  have hu : Continuous (poly I u) := by unfold poly phase; fun_prop
  have hv : Continuous (primeSum (2*X)) := by unfold primeSum phase; fun_prop
  have hb := mixed_bessel Set.univ MeasurableSet.univ _ _ hu hv F T (fun t _ _ => hT t)
  rw [Set.indicator_univ] at hb
  change (∑ n ∈ F, ‖coeff (fun t => poly I u t * poly (range (2*X+1)) primeWeight t) n‖ ^ 2) ≤ _ at hb
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_left (long_energy_chebyshev X) (sq_nonneg _)))
  apply sum_le_sum
  intro n hn
  rw [product_coefficient I u primeWeight (hF n hn),
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact le_rfl

theorem log_energy {k : ℕ} (hk : 1 ≤ k) :
    ((k:ℝ)^192)^2 *
      (log (2*2^k:ℕ) * (log 4 * (2*2^k:ℕ))) ≤ 32 * (k:ℝ)^385 * (2:ℝ)^k := by
  push_cast
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : log (2 * (2:ℝ)^k) ≤ 4 * k := by
    rw [log_mul (by norm_num) (by positivity), Real.log_pow]
    nlinarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2), hk']
  have h4 : log 4 ≤ 4 := Real.log_le_self (by norm_num)
  calc
    _ ≤ ((k:ℝ)^192)^2 * ((4 * k) * (4 * (2 * (2:ℝ)^k))) := by
      have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
      gcongr
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem exceptional_size {k d : ℕ} (hk : 12800 ≤ k)
    (hd : (d:ℝ) * ((k:ℝ)^200 / 20)^2 ≤ 32 * (k:ℝ)^385 * (2:ℝ)^k) :
    k^3 * d ≤ 2^k := by
  have hk' : (12800:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have h1 : (1:ℝ) ≤ k := by linarith
  have hp : (12800:ℝ) ≤ (k:ℝ)^12 := hk'.trans (le_self_pow₀ h1 (by decide))
  have h : (k:ℝ)^3 * d ≤ (2:ℝ)^k := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 32 * (k:ℝ)^385 by positivity)
    calc
      _ = (d:ℝ) * (k:ℝ)^388 * 12800 / 400 := by ring
      _ ≤ (d:ℝ) * (k:ℝ)^388 * (k:ℝ)^12 / 400 := by gcongr
      _ = (d:ℝ) * ((k:ℝ)^200 / 20)^2 := by ring
      _ ≤ _ := hd.trans_eq (by ring)
  exact_mod_cast h

end
end ShortFourier

open ShortFourier ThinWindowModel ThinWindowMinor

set_option maxRecDepth 4096 in
theorem minorBound :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, k ^ 3 * E.card ≤ 2 ^ k ∧
    ∀ m : ℕ, 2 ^ k + 2 * k ^ 200 ≤ m → m ≤ 2 * 2 ^ k → Even m → m ∉ E →
    |(∑ p ∈ Ioc (m-2*k^200) (m-k^200), theta p * theta (m-p)) -
      modelMass (Ico (k^200) (2*k^200)) (realWeight (k^12)) m| ≤ (k:ℝ)^200 / 20 := by
  filter_upwards [eventually_ge_atTop 12800, prime_approx] with k hk happ
  let I := Ico (k^200) (2*k^200)
  let u := fun a => theta a - realWeight (k^12) a
  let E := (Icc 0 (2*2^k)).filter (fun m => (k:ℝ)^200 / 20 < |modelMass I u m|)
  refine ⟨E,?_,?_⟩
  · have hF : ∀ m ∈ E, m ≤ 2*2^k := fun m hm => (mem_Icc.mp (mem_filter.mp hm).1).2
    have hT : ∀ t, ‖poly I u t‖ ≤ (k:ℝ)^192 := by
      intro t
      dsimp only [u]
      rw [poly_linear]
      exact happ t
    apply exceptional_size hk
    calc
      _ = ∑ _m ∈ E, ((k:ℝ)^200 / 20)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ E, modelMass I u m ^ 2 := by
        apply sum_le_sum
        intro m hm
        exact (pow_le_pow_left₀ (by positivity) (mem_filter.mp hm).2.le 2).trans_eq (sq_abs _)
      _ ≤ _ := (mass_energy I E u hF _ hT).trans (log_energy (by omega))
  · intro m h1 h2 _ he
    have h : |modelMass I u m| ≤ (k:ℝ)^200 / 20 :=
      le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, h2⟩,h⟩)
    dsimp only [I,u] at h
    rw [model_linear,model_reflect (by omega : 2*k^200 ≤ m) theta] at h
    exact h

end Gn

end

section

open Finset Filter
open BalancedShiftedResidues ThinBoundary ThinWindowMinor ThinWindowModel

namespace Gn
namespace Major
noncomputable section

def mass (q X j H : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ a : ZMod q, ‖residueWindow q 0 ((X:ℝ)+j) H a‖^2

lemma mass_def (q X j H : ℕ) [NeZero q] : mass q X j H =
    ∑ a : ZMod q, ‖residueWindow q 0 ((X:ℝ)+j) H a‖^2 := by
  simp only [mass,dite_eq_right (NeZero.ne q)]

lemma mass_nn (q X j H : ℕ) : 0 ≤ mass q X j H := by
  unfold mass
  split
  · exact le_rfl
  · exact sum_nonneg (fun _ _ => sq_nonneg _)

def total (k j : ℕ) := ∑ q ∈ Icc 1 (k^12), mass q (2^k) j (k^200)

lemma total_nn (k j : ℕ) : 0 ≤ total k j :=
  sum_nonneg fun _ _ => mass_nn ..

lemma individual {q k j : ℕ} [NeZero q] (hq : q ≤ k^12)
    (a : ZMod q) (hj : total k j ≤ (k:ℝ)^300) :
    ‖residueWindow q 0 (((2^k:ℕ):ℝ)+j) (k^200:ℕ) a‖ ≤ (k:ℝ)^150 := by
  have hq₀ := NeZero.pos q
  have h : mass q (2^k) j (k^200) ≤ (k:ℝ)^300 :=
    (single_le_sum (f := fun q => mass q (2^k) j (k^200))
      (fun _ _ => mass_nn ..) (mem_Icc.mpr ⟨hq₀,hq⟩)).trans hj
  rw [mass_def, show 300 = 150*2 from rfl, pow_mul] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (single_le_sum (f := fun a : ZMod q =>
    ‖residueWindow q 0 (((2^k:ℕ):ℝ)+j) (k^200:ℕ) a‖ ^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans h

lemma zero_identity {q b : ℕ} [NeZero q] (hb : b < q) (hcop : b.Coprime q) (y H : ℕ) :
    residueWindow q 0 y H (b : ZMod q) =
      (∑ p ∈ Ioc y (y+H), (ArithmeticFunction.vonMangoldt p : ℂ) *
        (if p % q = b then 1 else 0)) - (H : ℂ) / q.totient := by
  have hunit := (ZMod.isUnit_iff_coprime b q).mpr hcop
  have he : (y : ℝ) + (H:ℝ) = ↑(y+H) := (Nat.cast_add ..).symm
  rw [residueWindow,ite_eq_left hunit]
  have hpole : ∀ x : ℝ, BalancedShiftedFixedSharp.polePrimitive 0 x = x := by
    intro x
    simp [BalancedShiftedFixedSharp.polePrimitive,BalancedShiftedSmoothed.pole]
  rw [hpole,hpole,Complex.ofReal_add,add_sub_cancel_left,Complex.ofReal_natCast]
  unfold residuePrefix
  simp only [he,Nat.floor_natCast,Complex.ofReal_zero,zero_mul,Complex.cpow_zero,mul_one]
  rw [← sum_Ico_eq_sub (fun p : ℕ =>
    if (p:ZMod q) = (b:ZMod q) then (ArithmeticFunction.vonMangoldt p:ℂ) else 0)
    (show y+1 ≤ y+H+1 by omega),Ico_add_one_add_one_eq_Ioc]
  congr 1
  apply sum_congr rfl
  intro p _
  simp only [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hb, mul_ite,
    mul_one, mul_zero]

lemma triangle {a d e : ℝ} {S T R : ℂ}
    (ha : (a : ℂ) = S) (hr : R = T - (d:ℂ)) (he : ‖T-S‖ ≤ e) :
    |a-d| ≤ ‖R‖ + e := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,ha,hr,add_comm _ e]
  exact (norm_sub_le_norm_sub_add_norm_sub S T _).trans (add_le_add
    ((norm_sub_rev S T).le.trans he) le_rfl)

lemma mass_diff {y H q b : ℕ} [NeZero q] (hy : 1 ≤ y)
    (hb : b < q) (hcop : b.Coprime q) :
    |primeClassMass q b (y+2*H) H - (H:ℝ) / q.totient| ≤
      ‖residueWindow q 0 y H (b:ZMod q)‖ +
      (((H / y.sqrt + 1)*(Nat.log 2 (y+H)+1):ℕ):ℝ)*Real.log ((y:ℝ)+H) := by
  let w := fun p : ℕ => if p % q = b then (1:ℂ) else 0
  have h := ShortLinnikCells.prime_weight_error y H hy w
    (fun p _ => by unfold w; split <;> simp)
  have hm : (primeClassMass q b (y+2*H) H : ℂ) =
      ∑ p ∈ Ioc y (y+H), (ShortLinnikCells.primeWeight p : ℂ) * w p := by
    unfold primeClassMass
    rw [show y+2*H-2*H=y by omega,show y+2*H-H=y+H by omega,sum_filter,Complex.ofReal_sum]
    apply sum_congr rfl
    intro p _
    simp only [w,ShortLinnikCells.primeWeight,mul_ite,mul_one,mul_zero]
    split <;> simp
  refine triangle hm ?_ h
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact zero_identity hb hcop y H

lemma pow_cost {k y H : ℕ} (hk : 10 ≤ k) (hy : H ^ 2 < y) (hy' : y+H ≤ 2 * 2 ^ k) :
    (((H / y.sqrt + 1)*(Nat.log 2 (y+H)+1):ℕ):ℝ)*Real.log ((y:ℝ)+H) ≤ (k:ℝ)^4 := by
  have hdiv : H / y.sqrt ≤ 1 := by
    apply Nat.div_le_iff_le_mul (Nat.sqrt_pos.mpr (by omega)) |>.mpr
    have hl := Nat.le_sqrt'.mpr hy.le
    omega
  have hlog : Nat.log 2 (y+H) ≤ k+1 := by
    apply (Nat.log_mono_right hy').trans
    rw [mul_comm,← pow_succ,Nat.log_pow (by decide)]
  have hln : Real.log ((y:ℝ)+H) ≤ (k:ℝ)+1 := by
    rw [← Nat.cast_add]
    apply (Real.log_le_log (by exact_mod_cast (show 0 < y+H by omega)) (Nat.cast_le.mpr hy')).trans
    rw [mul_comm,← pow_succ,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_succ]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (↑((1+1)*(k+1+1):ℕ):ℝ) * ((k:ℝ)+1) := by
      apply mul_le_mul _ hln (by rw [← Nat.cast_add]; exact Real.log_natCast_nonneg _) (by positivity)
      exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right hdiv 1) (Nat.add_le_add_right hlog 1)
    _ ≤ (k:ℝ)^2 * (k:ℝ)^2 := by
      push_cast
      apply mul_le_mul _ _ (by positivity) (by positivity) <;> nlinarith
    _ = _ := by ring

set_option maxRecDepth 4096 in
lemma uniform_ap {k j q b : ℕ} (hk : 10 ≤ k) (hkX : k ^ 400 < 2 ^ k)
    (hj : 2^k+j+2*k^200 ≤ 2*2^k) (hg : total k j ≤ (k:ℝ)^300)
    (hq₀ : 1 ≤ q) (hq : q ≤ k^12) (hb : b < q) (hcop : b.Coprime q) :
    |primeClassMass q b (2^k+j+2*k^200) (k^200) - (↑(k^200:ℕ):ℝ) / q.totient| ≤
      (k:ℝ)^151 := by
  let _ : NeZero q := ⟨by omega⟩
  have h₀ := mass_diff (y := 2^k+j) (H := k^200) (by omega) hb hcop
  have hc := pow_cost (y := 2^k+j) (H := k^200) hk
    (by rw [← pow_mul]; exact hkX.trans_le (Nat.le_add_right _ _)) (by omega)
  rw [Nat.cast_add] at h₀ hc
  apply h₀.trans
  apply (add_le_add (individual hq (b:ZMod q) hg) hc).trans
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (k:ℝ)^150 + (k:ℝ)^150 := by gcongr <;> linarith
    _ ≤ _ := by
      rw [← mul_two,show 151 = 150 + 1 from rfl,pow_succ (k:ℝ) 150]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


lemma log_bounds {q X k : ℕ} (hk : 10 ≤ k) (hq : 1 ≤ q) (hqX : q ≤ X) (he : X = 2^k) :
    Real.log (24*(q:ℝ)*X)^2 ≤ (30*(k:ℝ))^2 ∧
    (2*Real.log (4*(X:ℝ))+2)^2 ≤ (30*(k:ℝ))^2 := by
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hX : (1:ℝ) ≤ X := hq'.trans (Nat.cast_le.mpr hqX)
  have hl : Real.log X ≤ (k:ℝ) := by
    rw [he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hq₁ := (Real.log_le_log (by linarith : (0:ℝ) < q) (Nat.cast_le.mpr hqX)).trans hl
  constructor
  · apply pow_le_pow_left₀ (Real.log_nonneg (by nlinarith))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_self (show (0:ℝ) ≤ 24 by norm_num)]
  · have h₀ := Real.log_nonneg (show 1 ≤ 4*(X:ℝ) by linarith)
    apply pow_le_pow_left₀ (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num)]

set_option maxRecDepth 4096 in
lemma variance_budget {C : ℝ} (_hC : 0 < C) {q X k : ℕ} (hk : 10000 ≤ k)
    (hc : C ≤ k) (hq : 1 ≤ q) (hqu : q ≤ k^12) (hqX : q ≤ X) (he : X = 2^k) :
    2*(C*(↑(k^200:ℕ):ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*X)^2) +
    2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 ≤ (k:ℝ)^204 * X := by
  obtain ⟨hl,hl'⟩ := log_bounds (by omega : 10 ≤ k) hq hqX he
  have hk' : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (q:ℝ) ≤ (k:ℝ)^201 := by
    exact_mod_cast hqu.trans (Nat.pow_le_pow_right (by omega) (by decide : 12 ≤ 201))
  rw [Nat.cast_pow]
  calc
    _ ≤ 2*((k:ℝ)*(k:ℝ)^200*(X:ℝ)*(30*(k:ℝ))^2) +
        2*(k:ℝ)^201*X*(30*(k:ℝ))^2 := by gcongr
    _ = 3600 * (k:ℝ)^203 * X := by ring
    _ ≤ (k:ℝ) * (k:ℝ)^203 * X := by gcongr; linarith
    _ = _ := by ring

set_option maxRecDepth 4096 in
lemma variance :
    ∀ᶠ k : ℕ in atTop, (∑ j ∈ range (2^k), total k j) ≤ (k:ℝ)^216 * ↑(2^k:ℕ) := by
  obtain ⟨C,hC,hmean⟩ := BalancedGoldbach.discrete_residue_mellin_mean LFunction_eq_zero_re
  filter_upwards [eventually_ge_atTop 10000, eventually_exponential 200 3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)] with k hk hX hc
  let X := 2^k
  have hpos : 1 ≤ k^200 := Nat.one_le_pow _ _ (by omega)
  have hqX : k^12 ≤ 2^k := (Nat.pow_le_pow_right (by omega : 0 < k)
    (by decide : 12 ≤ 200)).trans (by omega)
  have hlen : (↑(k^200:ℕ):ℝ) ≤ (↑(2^k:ℕ):ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hX.le
  unfold total
  rw [sum_comm]
  calc
    _ ≤ ∑ _q ∈ Icc 1 (k^12), (k:ℝ)^204 * ↑(2^k:ℕ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
      let _ : NeZero q := ⟨by omega⟩
      simp_rw [mass_def]
      rw [sum_comm]
      apply (hmean q 0 (2^k) (k^200) (by omega) (hq₂.trans hqX)
        (by rw [abs_zero]; positivity) hpos hlen).trans
      exact variance_budget hC hk hc hq₁ hq₂ (hq₂.trans hqX) rfl
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
        Nat.cast_pow]; ring

set_option maxRecDepth 4096 in
lemma bad_size {k : ℕ} (hk : 1 ≤ k)
    (h : (∑ j ∈ range (2^k), total k j) ≤ (k:ℝ)^216 * ↑(2^k:ℕ)) :
    k ^ 3 * ((range (2^k)).filter fun j => (k:ℝ)^300 < total k j).card ≤ 2^k := by
  let S := (range (2^k)).filter fun j => (k:ℝ)^300 < total k j
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (k:ℝ)^3 * S.card ≤ ↑(2^k:ℕ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^216 by positivity)
    calc
      _ = (S.card:ℝ) * (k:ℝ)^219 := by ring
      _ = ∑ _j ∈ S, (k:ℝ)^219 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, total k j := sum_le_sum fun j hj =>
        (pow_le_pow_right₀ hk' (by decide : 219 ≤ 300)).trans (mem_filter.mp hj).2.le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => total_nn k j)).trans h
  change k^3 * S.card ≤ 2^k
  exact_mod_cast hu

lemma row_error {k Q m H : ℕ}
    (ha : ∀ q ∈ Icc 1 Q, ∀ b ∈ units q,
      |primeClassMass q b m H - (H:ℝ) / q.totient| ≤ (k:ℝ)^151) :
    (∑ q ∈ Icc 1 Q, (q.totient:ℝ) *
      ∑ b ∈ units q, |primeClassMass q b m H - (H:ℝ) / q.totient|) ≤ (Q:ℝ)^3 * (k:ℝ)^151 := by
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, (Q:ℝ) * ((Q:ℝ) * (k:ℝ)^151) := by
      apply sum_le_sum
      intro q hq
      have hq' := (mem_Icc.mp hq).2
      have htot : (q.totient:ℝ) ≤ Q := by exact_mod_cast (Nat.totient_le q).trans hq'
      have hcard : ((units q).card:ℝ) ≤ Q := by
        exact_mod_cast (card_filter_le _ _).trans ((card_range q).le.trans hq')
      apply mul_le_mul htot _ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      apply (sum_le_sum (ha q hq)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]; ring

set_option maxRecDepth 4096 in
lemma good {k j : ℕ} (hk : 100 ≤ k) (hkX : k ^ 400 < 2 ^ k)
    (hj : 2^k+j+2*k^200 ≤ 2*2^k) (hg : total k j ≤ (k:ℝ)^300)
    (he : Even (2^k+j+2*k^200)) :
    let m := 2^k+j+2*k^200
    (∑ p ∈ win m (k^200), theta p) ≤ 2*(k:ℝ)^200 ∧
    (k:ℝ)^200 * 3 / 10 ≤ modelMass (Ico (k^200) (2*k^200)) (realWeight (k^12)) m := by
  intro m
  have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (1:ℝ) ≤ k := by linarith
  have h₁ : 1 ≤ k^12 := Nat.one_le_pow _ _ (by omega)
  have hdis {q b : ℕ} := uniform_ap (q := q) (b := b) (by omega : 10 ≤ k) hkX hj hg
  constructor
  · have hm := (abs_le.mp (hdis (q := 1) (b := 0) le_rfl h₁ (by decide) (by decide))).2
    change primeClassMass 1 0 m (k^200) - _ ≤ _ at hm
    simp only [primeClassMass, Nat.mod_one, filter_true, Nat.totient_one, Nat.cast_one,
      div_one, Nat.cast_pow] at hm
    have hpow := pow_le_pow_right₀ hk₁ (by decide : 151 ≤ 200)
    unfold win theta
    linarith
  · have hm : 2*k^200 ≤ m := by dsimp [m]; omega
    have hq : k^12 ≤ m-2*k^200 :=
      (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 12 ≤ 400)).trans
        (hkX.le.trans (by dsimp [m]; omega))
    rw [physical_row_identity hm hq]
    apply le_trans _ (model_floor_with_errors h₁ he (↑(k^200:ℕ):ℝ) (by positivity)
      (fun q b => primeClassMass q b m (k^200)))
    have hrow := row_error (k := k) (Q := k^12) (m := m) (H := k^200) (fun q hq b hb =>
      hdis (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
        (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2)
    apply le_trans _ (sub_le_sub_left hrow _)
    rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_add]
    have hpow : 30 * (k:ℝ)^187 ≤ (k:ℝ)^200 := by
      calc
        _ ≤ (k:ℝ) * (k:ℝ)^187 := by gcongr; linarith
        _ = (k:ℝ)^188 := by ring
        _ ≤ _ := pow_le_pow_right₀ hk₁ (by decide)
    norm_num
    linarith

end
end Major
open Major

set_option maxRecDepth 4096 in
theorem majorBound :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, k ^ 3 * E.card ≤ 2 ^ k ∧
    ∀ m : ℕ, 2 ^ k + 2 * k ^ 200 ≤ m → m ≤ 2 * 2 ^ k → Even m → m ∉ E →
    (∑ p ∈ win m (k^200), theta p) ≤ 2*(k:ℝ)^200 ∧
    (k:ℝ)^200 * 3 / 10 ≤ modelMass (Ico (k^200) (2*k^200)) (realWeight (k^12)) m := by
  filter_upwards [eventually_ge_atTop 100,eventually_exponential 400 1,variance] with k hk hkX hv
  rw [one_mul] at hkX
  let E := (range (2^k)).filter fun j => (k:ℝ)^300 < total k j
  refine ⟨E.image (fun j => 2^k+j+2*k^200),
    (Nat.mul_le_mul_left _ card_image_le).trans (bad_size (by omega) hv),?_⟩
  intro m hl hu he hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  rw [add_right_comm] at hj
  subst m
  apply good hk hkX hu _ he
  exact le_of_not_gt fun h => hn (mem_image.mpr ⟨j,
    mem_filter.mpr ⟨mem_range.mpr (by have := Nat.one_le_pow 200 k (by omega); omega),h⟩,rfl⟩)

theorem short : Short := by
  unfold Short
  filter_upwards [majorBound,minorBound] with k hm hn
  obtain ⟨E,hE,hgood⟩ := hm
  obtain ⟨F,hF,hgood'⟩ := hn
  refine ⟨E ∪ F,?_,fun m hl hu he hh => ?_⟩
  · apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
    rw [mul_add]
    omega
  · rw [mem_union,not_or] at hh
    obtain ⟨ht,hd⟩ := hgood m hl hu he hh.1
    have hc := abs_le.mp (hgood' m hl hu he hh.2)
    exact ⟨ht, by linarith⟩

end Gn

end
