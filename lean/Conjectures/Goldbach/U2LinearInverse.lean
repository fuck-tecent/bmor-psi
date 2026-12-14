import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.U2WindowFrequency
import Conjectures.Goldbach.U2BilinearRational
import Conjectures.Goldbach.U2ProgressionRecovery
import Conjectures.Goldbach.U2WindowDistance
import Conjectures.Goldbach.U2BandSieve
import Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit

open Finset
namespace WindowBand

private noncomputable def char (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

set_option maxHeartbeats 750000 in
private lemma square_err {L R x X : ℕ} (hL : 0 < L) (hx : x ≤ 2*X)
    (P : Finset ℕ) (hP : P ⊆ Ioc L R) :
    (∑ p ∈ P, (((Ioc x (2*x)).filter (fun n => p^2 ∣ n)).card : ℝ)) ≤ 4*(X:ℝ) / L := by
  have hle (p : ℕ) (hp : p ∈ P) :
      (((Ioc x (2*x)).filter (fun n => p^2 ∣ n)).card : ℝ) ≤
        4*(X:ℝ) * ((p:ℝ)^2)⁻¹ := by
    have hpp := (mem_Ioc.mp (hP hp)).1
    have hp0 : 0 < p := by omega
    have hq : 0 < p^2 := by
      positivity
    have hc : ((Ioc x (2*x)).filter (fun n => p^2 ∣ n)).card ≤
        (Ioc 0 (4*X / p^2)).card := by
      refine card_le_card_of_injOn (fun n => n / p^2) ?_ ?_
      · intro n hn
        obtain ⟨hn, hd⟩ := mem_filter.mp hn
        rw [mem_Ioc] at hn
        have eq := Nat.div_mul_cancel hd
        apply mem_Ioc.mpr
        refine ⟨?_, (Nat.le_div_iff_mul_le hq).mpr (by rw [eq]; omega)⟩
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq
      · intro n hn m hm heq
        change n / p^2 = m / p^2 at heq
        have e := Nat.div_mul_cancel (mem_filter.mp hn).2
        rw [heq, Nat.div_mul_cancel (mem_filter.mp hm).2] at e
        exact e.symm
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^2)).mpr
    have hh := (Nat.le_div_iff_mul_le hq).mp hc
    exact_mod_cast hh
  calc
    _ ≤ ∑ p ∈ P, 4*(X:ℝ) * ((p:ℝ)^2)⁻¹ := sum_le_sum hle
    _ = 4*(X:ℝ) * ∑ p ∈ P, ((p:ℝ)^2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ 4*(X:ℝ) * (L:ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show P ⊆ Ioc L (max L R) from fun p hp =>
          mem_Ioc.mpr ⟨(mem_Ioc.mp (hP hp)).1,(mem_Ioc.mp (hP hp)).2.trans (le_max_right _ _)⟩)
        (fun i _ _ => by positivity)) ?_
      exact (sum_Ioc_inv_sq_le_sub hL.ne' (le_max_left _ _)).trans
        (sub_le_self _ (by positivity))
    _ = _ := (div_eq_mul_inv _ _).symm

private lemma split_dyadic (m : ℕ) (w : ℕ → ℂ) :
    (∑ p ∈ Ioc 1 (2^m), w p) =
    ∑ j ∈ range m, ∑ p ∈ Ioc (2^j) (2*2^j), w p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, pow_succ']
    exact (sum_Ioc_consecutive w (by exact Nat.one_le_pow m 2 (by decide))
      (by omega)).symm

private noncomputable def column (X x H : ℕ) (α : ℝ) (u v : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 (3*X),
    if x < p*b ∧ p*b ≤ x+H then u p * v b * char (α*(p*b : ℕ)) else 0

private lemma col_eq (X x H A p : ℕ) (hx : x+H ≤ 3*X) (hA : 0 < A) (hp : A < p)
    (α : ℝ) (u v : ℕ → ℂ) :
    column X x H α u v p =
    ∑ b ∈ Icc 1 (3*X/A),
      if x < p*b ∧ p*b ≤ x+H then u p * v b * char (α*(p*b : ℕ)) else 0 := by
  symm
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) ?_
  intro b hb hn
  refine ite_eq_right ?_
  intro hit
  apply hn
  refine mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (Nat.le_div_iff_mul_le hA).mpr ?_⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right b hp.le).trans (hit.2.trans hx)

private lemma reorganize (X x H : ℕ) (hx : x+H ≤ 3*X) (hH : H ≤ x)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (f v : ℕ → ℂ) (α : ℝ) :
    (∑ n ∈ Ioc x (2*x), (∑ p ∈ P.filter (fun p => p ∣ n), f p * v (n/p)) *
      (if n ≤ x+H then char (α*n) else 0)) =
    ∑ p ∈ P, column X x H α f v p := by
  simp_rw [sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have pp := (hP _ hp).pos
  unfold column
  have hrewrite (n : ℕ) :
      (if p ∣ n then f p * v (n / p) * (if n ≤ x + H then char (α*n) else 0) else 0) =
      if p ∣ n ∧ n ≤ x+H then f p * v (n/p) * char (α*n) else 0 := by
    split_ifs <;> simp_all only [mul_zero, and_self, and_false, false_and, not_false_eq_true]
      <;> tauto
  simp_rw [hrewrite]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun n => n/p) (fun b => p*b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hdiv,hle⟩ := mem_filter.mp hn
    rw [mem_Ioc] at hn
    have he := Nat.mul_div_cancel' hdiv
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.div_le_self n p).trans (hle.trans hx)⟩,
      by rw [he]; exact ⟨hn.1,hle⟩⟩
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) pp
  · intro b hb
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,by omega⟩,dvd_mul_right p b,h2⟩
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2.1
  · exact fun b _ => Nat.mul_div_cancel_left b pp
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2.1]

set_option maxHeartbeats 650000 in
private lemma take_band (X Y x H : ℕ) (hY : 4 ≤ Y) (hX : 2^(Y^100 : ℕ) ≤ X)
    (hx : x+H ≤ 3*X) (α : ℝ) (f v : ℕ → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (P : Finset ℕ) (hP : P ⊆ Ioc (Y^200) (2^(Y^8 : ℕ)))
    (hlarge : (X:ℝ) / (Y:ℝ)^3 < ‖∑ p ∈ P, column X x H α f v p‖) :
    ∃ A : ℕ, Y^190 ≤ A ∧ A^3 ≤ X ∧ ∃ u : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) ∧
      (X:ℝ) / (Y:ℝ)^11 ≤ ‖∑ a ∈ Ioc A (2*A), ∑ b ∈ Icc 1 (3*X/A),
        if x < a*b ∧ a*b ≤ x+H then u a * v b * char (α*(a*b : ℕ)) else 0‖ := by
  have y : 0 < Y := by omega
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hX
  let u := fun p => if p ∈ P then f p else 0
  let w := column X x H α u v
  have hu : ∀ a, ‖u a‖ ≤ 1 := by
    intro p
    dsimp [u]
    split
    · exact hf p
    · simp
  have hz (p : ℕ) (hp : p ∉ P) : w p = 0 := by simp [w, column, u, hp]
  have heq : ∑ p ∈ P, column X x H α f v p = ∑ p ∈ Ioc 1 (2^(Y^8 : ℕ)), w p := by
    have hsub : P ⊆ Ioc 1 (2^(Y^8 : ℕ)) :=
      hP.trans (Ioc_subset_Ioc (show 1 ≤ Y^200 from Nat.one_le_pow _ _ y) le_rfl)
    refine (sum_congr rfl (g := w) ?_).trans (sum_subset hsub (fun p _ hp => hz p hp))
    intro p hp
    simp [w, column, u, hp]
  rw [heq, split_dyadic] at hlarge
  have hsum : ∑ _j ∈ range (Y^8), (X:ℝ)/(Y:ℝ)^11 <
      ∑ j ∈ range (Y^8), ‖∑ p ∈ Ioc (2^j) (2*2^j), w p‖ := by
    apply lt_of_lt_of_le _ (norm_sum_le _ _)
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
    convert hlarge using 1
    field_simp
  obtain ⟨j, hj, hjw⟩ := exists_lt_of_sum_lt hsum
  let A : ℕ := 2^j
  have ap : 0 < A := by unfold A; positivity
  have hal : Y^190 ≤ A := by
    by_contra! h
    have h2 : 2*A ≤ Y^200 := by
      calc
        2*A ≤ Y * Y^190 := Nat.mul_le_mul (by omega) h.le
        _ = Y^191 := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right y (by decide)
    have hempty : ∑ p ∈ Ioc A (2*A), w p = 0 := by
      refine sum_eq_zero fun p hp => hz p (fun hm => ?_)
      have := (mem_Ioc.mp hp).2
      have := (mem_Ioc.mp (hP hm)).1
      omega
    change (X:ℝ)/(Y:ℝ)^11 < ‖∑ p ∈ Ioc A (2*A), w p‖ at hjw
    rw [hempty, norm_zero] at hjw
    exact (not_lt_of_ge (by positivity)) hjw
  have hax : A^3 ≤ X := by
    unfold A
    rw [← pow_mul]
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) hX
    calc
      j*3 ≤ Y^8 * Y := Nat.mul_le_mul (mem_range.mp hj).le (by omega)
      _ = Y^9 := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right y (by decide)
  refine ⟨A,hal,hax,u,hu,le_trans hjw.le (le_of_eq (congrArg norm ?_))⟩
  exact sum_congr rfl fun p hp => col_eq X x H A p hx ap (mem_Ioc.mp hp).1 α u v

private lemma keep (X Y : ℝ) (hX : 0 < X) (hY : 4 ≤ Y) :
    2*X/Y^3 + 2*(4*X/Y^200) + X/Y^3 < X/Y := by
  have yp : 0 < Y := by linarith
  have hsmall : 4*X/Y^200 ≤ 4*X/Y^3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ Y) (by decide))
  have h11 : 11*X/Y^3 < X/Y := by
    have h : 11 < Y^2 := by nlinarith only [hY]
    field_simp
    linarith only [h]
  calc
    _ ≤ 2*X/Y^3 + 2*(4*X/Y^3) + X/Y^3 := by gcongr
    _ = 11*X/Y^3 := by ring
    _ < _ := h11

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem extract_band : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => f 1 = 1 ∧ (∀ n, ‖f n‖ ≤ 1) ∧
      ∀ m n : ℕ, Nat.Coprime m n → f (m*n) = f m * f n
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ X Y : ℕ, Y₀ ≤ Y → 2^(Y^100 : ℕ) ≤ X →
    ∀ x H : ℕ, X ≤ x → x ≤ 2*X → 1 ≤ H → H ≤ X →
    ∀ (f : ℕ → ℂ) (α : ℝ), B f →
    (X : ℝ) / Y ≤ ‖∑ n ∈ Finset.Ioc x (x+H), f n * e (α*n)‖ →
    ∃ A : ℕ, Y^190 ≤ A ∧ A^3 ≤ X ∧ ∃ u v : ℕ → ℂ,
    (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
    (X : ℝ) / (Y : ℝ)^11 ≤
      ‖∑ a ∈ Finset.Ioc A (2*A), ∑ b ∈ Finset.Icc 1 (3*X/A),
        if x < a*b ∧ a*b ≤ x+H then u a * v b * e (α*(a*b : ℕ)) else 0‖) := by
  classical
  intro B e
  obtain ⟨N,hN,sieve⟩ := Conjectures.Goldbach.U2BandSieve
  refine ⟨max N 4, by omega, ?_⟩
  intro X Y hy hX x H hx hx2 _ hh f α hf hcorr
  have hy4 : 4 ≤ Y := by omega
  have yp : 0 < Y := by omega
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hX
  let P := (Ioc (Y^200) (2^(Y^8 : ℕ))).filter Nat.Prime
  have ps : P ⊆ Ioc (Y^200) (2^(Y^8 : ℕ)) := filter_subset _ _
  have hp : ∀ p ∈ P, p.Prime := fun p h => (mem_filter.mp h).2
  let hit := fun n : ℕ => (P.filter (fun p => p ∣ n)).card
  let v := fun b : ℕ => f b / ((1 + hit b : ℕ) : ℂ)
  let F := fun n : ℕ => if n ≤ x+H then char (α*n) else 0
  let I := Ioc x (2*x)
  have hv : ∀ b, ‖v b‖ ≤ 1 := by
    intro b
    unfold v
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast (Nat.le_add_right 1 (hit b)))).trans
      (hf.2.1 b)
  have hF : ∀ n, 1 ≤ n → ‖f n‖ ≤ 1 ∧ ‖F n‖ ≤ 1 := by
    intro n _
    refine ⟨hf.2.1 n, ?_⟩
    unfold F
    split <;> simp [char, Complex.norm_exp]
  have he : ‖(∑ n ∈ I, f n * F n) -
      (∑ n ∈ I, (∑ p ∈ P.filter (fun p => p ∣ n), f p * v (n/p)) * F n)‖ ≤
      ((I.filter (fun n => hit n = 0)).card : ℝ) +
        2 * ∑ p ∈ P, ((I.filter (fun n => p^2 ∣ n)).card : ℝ) := by
    have hr := (Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit
      x 1 P (by omega) hp).2 f F (fun a b _ _ h => hf.2.2 a b h) hF
    dsimp only at hr
    convert hr using 1 <;> congr!
  have hsum : ∑ n ∈ I, f n * F n = ∑ n ∈ Ioc x (x+H), f n * e (α*n) := by
    unfold I F
    simp_rw [mul_ite, mul_zero, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  rw [hsum, show (∑ n ∈ I, (∑ p ∈ P.filter (fun p => p ∣ n), f p * v (n/p)) * F n) =
      ∑ p ∈ P, column X x H α f v p from reorganize X x H (by omega) (by omega) P hp f v α] at he
  have hav : ((I.filter (fun n => hit n = 0)).card : ℝ) ≤ 2*(X:ℝ)/(Y:ℝ)^3 := by
    have hs := sieve (2*X) Y (by omega) (by omega)
    have hsub : I.filter (fun n => hit n = 0) ⊆
        (Icc 1 (3*(2*X))).filter (fun n => ∀ p ∈ P, ¬p ∣ n) := by
      intro n hn
      obtain ⟨hn,hzero⟩ := mem_filter.mp hn
      have hni := mem_Ioc.mp hn
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩
      intro p hp hd
      exact (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩).ne' hzero
    apply (le_div_iff₀ (by positivity : 0 < (Y:ℝ)^3)).mpr
    exact_mod_cast (Nat.mul_le_mul_right (Y^3) (card_le_card hsub)).trans hs
  have hsq : (∑ p ∈ P, ((I.filter (fun n => p^2 ∣ n)).card : ℝ)) ≤
      4*(X:ℝ)/(Y:ℝ)^200 := by
    simpa only [Nat.cast_pow] using square_err (by positivity) hx2 P ps
  have hlarge : (X:ℝ)/(Y:ℝ)^3 < ‖∑ p ∈ P, column X x H α f v p‖ := by
    have h := (norm_sub_norm_le _ _).trans he
    have hk := keep (X:ℝ) (Y:ℝ) (by positivity) (by exact_mod_cast hy4)
    linarith only [hcorr,h,hav,hsq,hk]
  obtain ⟨A,hl,hu,u,hU,hw⟩ :=
    take_band X Y x H hy4 hX (by omega) α f v hf.2.1 P ps hlarge
  exact ⟨A, hl, hu, u, v, hU, hv, hw⟩

end WindowBand

open Finset Real

namespace WindowAssembly

private noncomputable def distance (X : ℕ) (f : ℕ → ℂ) :=
  sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ log (2*(X : ℝ)^2) ^ (1/125 : ℝ) ∧
    ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ)^2 ∧
    r = ∑ p ∈ (Icc 2 (X/2)).filter Nat.Prime,
      (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * log p)).re) / (p : ℝ)}

private lemma dist_eq (X : ℕ) (f g : ℕ → ℂ) (h : ∀ n, 0 < n → f n = g n) :
    distance X f = distance X g := by
  unfold distance
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun χ => exists_congr fun t => and_congr_right fun _ => ?_
  have hs : ∀ p ∈ (Icc 2 (X/2)).filter Nat.Prime, f p = g p :=
    fun p hp => h p (mem_filter.mp hp).2.pos
  apply iff_of_eq
  apply congrArg (fun y : ℝ => r = y)
  refine sum_congr rfl fun p hp => ?_
  rw [hs p hp]

private noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

private lemma translate (x H : ℕ) (g : ℕ → ℂ) (α : ℝ) :
    ‖∑ n ∈ Icc 1 H, g (x+n) * e (α*n)‖ =
    ‖∑ n ∈ Ioc x (x+H), g n * e (α*n)‖ := by
  have he : ‖e (α*x)‖ = 1 := by simp [e, Complex.norm_exp]
  have hs : ∑ n ∈ Ioc x (x+H), g n * e (α*n) =
      e (α*x) * ∑ n ∈ Icc 1 H, g (x+n) * e (α*n) := by
    rw [mul_sum]
    symm
    refine sum_bij' (fun n _ => x+n) (fun n _ => n-x) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Icc, mem_Ioc] at *
      omega
    · intro n hn
      simp only [mem_Icc, mem_Ioc] at *
      omega
    · intros
      omega
    · intro n hn
      have := mem_Ioc.mp hn
      omega
    · intro n _
      have h : e (α * ↑(x+n)) = e (α*x) * e (α*n) := by
        rw [e, e, e, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h]
      ring
  rw [hs, norm_mul, he, one_mul]

-- Choose one integer clearing all fixed thresholds and the Fourier loss.
private lemma choose_scale (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ X H η : ℝ, 0 < H → H ≤ X → 0 < η → η ≤ 1 →
      ∃ Y : ℕ, N ≤ Y ∧ 2 ≤ Y ∧ X / Y ≤ c * H * η^2 ∧
        log Y ≤ L * (log (2/η) + (1 + log (3*X/H))) := by
  let D : ℝ := (N : ℝ) + 2 + 1/c
  have hd : 2 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N, one_div_pos.mpr hc]
  have dp : 0 < D := by linarith
  have dl : 0 ≤ log (2*D) := log_nonneg (by linarith)
  refine ⟨log (2*D) + 2, by positivity, ?_⟩
  intro X H η hp hx hη he
  have xp := hp.trans_le hx
  let W := 3*X/H
  let Z := 2/η
  have hw : 1 ≤ W := (le_div_iff₀ hp).mpr (by linarith)
  have hz : 1 ≤ Z := (le_div_iff₀ hη).mpr (by linarith)
  have wp : 0 < W := by linarith
  have zp : 0 < Z := by linarith
  let R := D * W * Z^2
  have hr : D ≤ R :=
    (le_mul_of_one_le_right dp.le hw).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz))
  let Y := ⌈R⌉₊
  have hy : R ≤ (Y:ℝ) := Nat.le_ceil R
  have hy2 : (2:ℝ) ≤ Y := hd.trans (hr.trans hy)
  have hn : (N:ℝ) ≤ Y := by
    apply le_trans _ (hr.trans hy)
    unfold D
    linarith [one_div_pos.mpr hc]
  refine ⟨Y, by exact_mod_cast hn, by exact_mod_cast hy2, ?_, ?_⟩
  · apply (div_le_iff₀ (show (0:ℝ) < Y by linarith)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
    have hcd : 1 ≤ D*c := (div_le_iff₀ hc).mp (by
      unfold D
      linarith [Nat.cast_nonneg (α := ℝ) N])
    calc
      X ≤ 12 * X * (D*c) := le_trans (by linarith : X ≤ 12*X)
        (le_mul_of_one_le_right (by positivity) hcd)
      _ = c * H * η^2 * R := by unfold R W Z; field_simp; ring
  · have hu : (Y:ℝ) ≤ 2*D * W * Z^2 := by
      have h : (Y:ℝ) < R + 1 := Nat.ceil_lt_add_one (by unfold R; positivity)
      rw [mul_assoc 2 D W, mul_assoc 2 (D*W)]
      change (Y:ℝ) ≤ 2 * R
      linarith
    have hl := log_le_log (by linarith : (0:ℝ) < Y) hu
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) wp.ne',
      log_pow] at hl
    norm_num at hl
    change log Y ≤ (log (2*D) + 2) * (log Z + (1 + log W))
    nlinarith only [hl, log_nonneg hz, log_nonneg hw, dl]

private lemma contrib {q : ℕ} (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    let w := (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * log p)).re) / (p:ℝ)
    0 ≤ w ∧ w ≤ 2 * (1 / (p:ℝ)) := by
  have h : ‖f p * star (χ p) * Complex.exp (-Complex.I * t * log p)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_star]
    have ht : ‖Complex.exp (-Complex.I * t * log p)‖ = 1 := by
      generalize log (p : ℝ) = v
      simp [Complex.norm_exp]
    rw [ht, mul_one]
    exact (mul_le_mul_of_nonneg_right (hf p) (norm_nonneg _)).trans (by rw [one_mul]; exact χ.norm_le_one _)
  have h' := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  dsimp only
  rw [← mul_div_assoc, mul_one]
  exact ⟨div_nonneg (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

-- In the complementary range Mertens alone costs at most a constant times log Y.
set_option maxHeartbeats 800000 in
private lemma small :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 16 ≤ X → 2 ≤ Y → X < 2^(Y^100 : ℕ) →
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → distance X g ≤ C * log Y := by
  obtain ⟨M,γ,D,hD,_,hm⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let T := 2 * (|M| + D)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨200 + T / log 2, by positivity, ?_⟩
  intro X Y hx hy hs g hg
  have x : (16:ℝ) ≤ X := by exact_mod_cast hx
  have y : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have yp : 0 < (Y:ℝ) := by linarith
  have ly := log_le_log (by norm_num : (0:ℝ) < 2) y
  have hm0 : 3 ≤ X/2 := by omega
  have xm : (3:ℝ) ≤ ((X/2:ℕ):ℝ) := by exact_mod_cast hm0
  have mp : 0 < ((X/2:ℕ):ℝ) := by linarith
  have lm : 1 ≤ log ((X/2:ℕ):ℝ) := by
    rw [← exp_le_exp, exp_log mp]
    linarith [exp_one_lt_d9]
  have hq : ((1:ℕ):ℝ) ≤ log (2*(X:ℝ)^2) ^ (1/125 : ℝ) := by
    rw [Nat.cast_one]
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [← exp_le_exp, exp_log (by nlinarith : (0:ℝ) < 2*(X:ℝ)^2)]
    nlinarith [exp_one_lt_d9]
  have hl : log ((X/2:ℕ):ℝ) ≤ (Y:ℝ)^100 := by
    have hx' : ((X/2:ℕ):ℝ) ≤ (2:ℝ)^(Y^100 : ℕ) := by
      exact_mod_cast (show X/2 ≤ 2^(Y^100 : ℕ) by omega)
    have hlog := log_le_log mp hx'
    rw [log_pow, Nat.cast_pow] at hlog
    exact hlog.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have hll := log_le_log (by linarith : 0 < log ((X/2:ℕ):ℝ)) hl
  rw [log_pow] at hll
  norm_num at hll
  unfold distance
  refine le_trans (csInf_le ?_ ⟨1, le_rfl, hq, 1, 0, by simp, rfl⟩) ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨q,_,_,χ,t,_,rfl⟩
    exact sum_nonneg fun p _ => (contrib g hg χ t p).1
  · refine le_trans (sum_le_sum fun p _ =>
      (contrib g hg (1 : DirichletCharacter ℂ 1) 0 p).2) ?_
    rw [← mul_sum]
    have upper := (abs_le.mp (hm (X/2) hm0).2.1).2.trans (div_le_self hD.le lm)
    have hdec : (fun p : ℕ => Classical.propDecidable (Nat.Prime p)) =
        Nat.decidablePrime := Subsingleton.elim _ _
    rw [hdec] at upper
    have hT : T ≤ T / log 2 * log Y := by
      simpa [h2.ne'] using mul_le_mul_of_nonneg_left ly (show 0 ≤ T / log 2 by positivity)
    rw [add_mul]
    unfold T at *
    linarith only [hT,upper,hll,le_abs_self M]

end WindowAssembly

open WindowAssembly

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.U2LinearInverse : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m*n) = f m * f n
    let U := fun (H : ℕ) (f : ℕ → ℂ) =>
      let I := Finset.Icc (1 : ℤ) (H : ℤ)
      let J := Finset.Icc (-(H : ℤ)) (H : ℤ)
      let Q := (I ×ˢ J ×ˢ J).filter (fun (n,a,b) => n+a ∈ I ∧ n+b ∈ I ∧ n+a+b ∈ I)
      (‖∑ w ∈ Q, f w.1.toNat * star (f (w.1+w.2.1).toNat) *
        star (f (w.1+w.2.2).toNat) * f (w.1+w.2.1+w.2.2).toNat‖ /
        (Q.card : ℝ)) ^ (1/4 : ℝ)
    let m := fun (X : ℕ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ,
      1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*(X : ℝ)^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ)^2 ∧
      r = ∑ p ∈ (Finset.Icc 2 (X/2)).filter Nat.Prime,
        (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
    ∀ x H : ℕ, X ≤ x → x ≤ 2*X → 1 ≤ H → H ≤ X →
    ∀ (f : ℕ → ℂ) (η : ℝ), B f → 0 < η → η ≤ 1 →
    η ≤ U H (fun n => f (x+n)) →
    m X f ≤ C * (Real.log (2/η) + (1 + Real.log (3*(X : ℝ)/H)))) := by
  classical
  intro B U m
  obtain ⟨c, hc, freq⟩ := Conjectures.Goldbach.U2WindowFrequency
  obtain ⟨N₁, _, extract⟩ := WindowBand.extract_band
  obtain ⟨N₂, _, rational⟩ := Conjectures.Goldbach.U2BilinearRational
  obtain ⟨N₃, _, recover⟩ := Conjectures.Goldbach.U2ProgressionRecovery
  obtain ⟨C, hC, dist⟩ := Conjectures.Goldbach.U2WindowDistance
  obtain ⟨D, hD, crude⟩ := small
  obtain ⟨L, hL, scale⟩ := choose_scale c hc (max N₁ (max N₂ N₃))
  refine ⟨(C+D)*L, by positivity, ?_⟩
  intro X hx x H hxx hx2 hH hHX f η hf hη hη1 hu
  let g := fun n : ℕ => if n = 0 then (0:ℂ) else f n
  have eq : ∀ n : ℕ, 0 < n → f n = g n := fun n hn => by simp [g, hn.ne']
  have hg : ∀ n, ‖g n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn]
    rw [← eq n (by omega)]
    exact hf.2.1 n (by omega)
  have bg : g 1 = 1 ∧ (∀ n, ‖g n‖ ≤ 1) ∧
      ∀ a b : ℕ, Nat.Coprime a b → g (a*b) = g a * g b := by
    refine ⟨(eq 1 (by decide)).symm.trans hf.1, hg, ?_⟩
    intro a b hab
    by_cases ha : a = 0
    · simp [ha, g]
    by_cases hb : b = 0
    · simp [hb, g]
    have ap : 0 < a := by omega
    have bp : 0 < b := by omega
    rw [← eq a ap, ← eq b bp, ← eq (a*b) (by positivity)]
    exact hf.2.2 a b ap bp hab
  obtain ⟨Y,hYN,hY,hlow,hlog⟩ := scale X H η
    (by exact_mod_cast (show 0 < H by omega)) (by exact_mod_cast hHX) hη hη1
  have ly : 0 ≤ log Y := log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  change distance X f ≤ _
  rw [dist_eq X f g eq, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ C + D))
  by_cases big : 2^(Y^100 : ℕ) ≤ X
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) ly)
    have hshift : (fun n => f (x+n)) = (fun n => g (x+n)) :=
      funext fun n => eq (x+n) (by omega)
    rw [hshift] at hu
    obtain ⟨α, hα⟩ := freq H (fun n => g (x+n)) hH (fun n => hg (x+n))
    have corr : (X:ℝ) / Y ≤ ‖∑ n ∈ Ioc x (x+H), g n * e (α*n)‖ := by
      rw [← translate]
      exact hlow.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hu 2)
        (by positivity : 0 ≤ c * (H:ℝ))).trans hα)
    obtain ⟨A,hA,hAX,u,v,hU,hV,hbil⟩ :=
      extract X Y (by omega) big x H hxx hx2 hH hHX g α bg corr
    have hr := rational X Y (by omega) big x H hxx hx2 hH hHX A α u v hA hAX hU hV hbil
    obtain ⟨a,d,k,ha,hd,hk,hend,hsum⟩ :=
      recover X Y (by omega) big x H hxx hx2 hH hHX g α hg corr hr
    exact dist X Y a d k g hx hY bg ha hd hk hend hsum
  · exact (crude X Y hx hY (lt_of_not_ge big) g hg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) ly)
