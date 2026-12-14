import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSumDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpK3
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDetect
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSplit

/-!
The two elementary errors from detection and splitting are measured in the
same units after cancelling c. The positive factor C²p(p-1) is independent
of the auxiliary prime and cancels after the two finite averages.
-/

noncomputable section
namespace Dwork.FKM
open Finset

private theorem compare_atom {p c : ℕ} [Fact p.Prime] [Fact c.Prime]
    {f g z w : ℂ} {E : ℝ} (C : ℝ)
    (hd : ‖f - (c:ℂ) * ((p:ℂ)-1) * g‖ ≤ (c:ℝ) * ((p:ℝ)-1) * E)
    (hs : ‖g - z‖ ≤ E) (hw : ‖w‖ ≤ 1) :
    ‖((C:ℂ)^2 * (p:ℂ) / (c:ℂ)) * w * f -
      ((C^2 * p * ((p:ℝ)-1) : ℝ) : ℂ) * (w * z)‖ ≤
      C^2 * p * ((p:ℝ)-1) * (2 * E) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast (Fact.out : c.Prime).pos
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : c.Prime).ne_zero
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ‖f - (c:ℂ) * ((p:ℂ)-1) * z‖ ≤ (c:ℝ) * ((p:ℝ)-1) * (2 * E) := by
    calc
      _ = ‖(f - (c:ℂ) * ((p:ℂ)-1) * g) + (c:ℂ) * ((p:ℂ)-1) * (g - z)‖ := by
        congr 1
        ring
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have he : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.le)]
        rw [he]
        exact (add_le_add hd (mul_le_mul_of_nonneg_left hs
          (mul_nonneg hc.le (sub_nonneg.mpr hp.le)))).trans_eq (by ring)
  have he : ((C:ℂ)^2 * (p:ℂ) / (c:ℂ)) * w * f -
      ((C^2 * p * ((p:ℝ)-1) : ℝ) : ℂ) * (w * z) =
      ((C:ℂ)^2 * (p:ℂ) / (c:ℂ)) * w * (f - (c:ℂ) * ((p:ℂ)-1) * z) := by
    push_cast
    field_simp
  rw [he, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hw) hm
    (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

private theorem compare_sum {ι : Type*} {K E : ℝ}
    (I : Finset ι) (f g : ι → ℂ)
    (h : ∀ i ∈ I, ‖f i - (K:ℂ) * g i‖ ≤ K * E) :
    ‖(∑ i ∈ I, f i) - (K:ℂ) * (∑ i ∈ I, g i)‖ ≤ K * (I.card * E) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring))

private theorem compare_finish {ι κ : Type*} (Cs : Finset ι) (Ls : Finset κ)
    (hCs : Cs.Nonempty) {K E V : ℝ} (hK : 0 < K)
    (f : ι → κ → ℂ) (g : κ → ℂ)
    (hf : ∀ c ∈ Cs, ∀ l ∈ Ls, ‖f c l - (K:ℂ) * g l‖ ≤ K * E)
    (hv : ‖∑ c ∈ Cs, ∑ l ∈ Ls, f c l‖ ≤ ((Cs.card:ℝ)*Ls.card)*K*V) :
    ‖∑ l ∈ Ls, g l‖ ≤ (Ls.card:ℝ) * (V + E) := by
  have hd := compare_sum (K:=K) (E:=(Ls.card:ℝ)*E) Cs
    (fun c => ∑ l ∈ Ls, f c l) (fun _ => ∑ l ∈ Ls, g l)
    (fun c hc => compare_sum Ls (f c) g (hf c hc))
  rw [sum_const, nsmul_eq_mul] at hd
  have hc : (0:ℝ) < Cs.card := by exact_mod_cast card_pos.mpr hCs
  apply le_of_mul_le_mul_left _ (mul_pos hK hc)
  calc
    _ = ‖(K:ℂ) * ((Cs.card:ℂ) * (∑ l ∈ Ls, g l))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK,
        Complex.norm_natCast, mul_assoc]
    _ ≤ ‖∑ c ∈ Cs, ∑ l ∈ Ls, f c l‖ +
        ‖(∑ c ∈ Cs, ∑ l ∈ Ls, f c l) - (K:ℂ) * ((Cs.card:ℂ) * (∑ l ∈ Ls, g l))‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le
        (∑ c ∈ Cs, ∑ l ∈ Ls, f c l)
        ((∑ c ∈ Cs, ∑ l ∈ Ls, f c l) - (K:ℂ) * ((Cs.card:ℂ) * (∑ l ∈ Ls, g l)))
    _ ≤ _ := (add_le_add hv hd).trans_eq (by ring)

theorem amp_compare {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {a : ZMod p} {P R α β γ V : ℝ}
    (h : AmpRange p Cs Ls C L M T D)
    (h32 : 32*M*L < C) (hML : M*L^2 ≤ C) (hp : L^2 ≤ (p:ℝ))
    (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hm : P*R=M) (hCs : Cs.Nonempty)
    (he : ampSum a Cs Ls C P R M T α β γ D =
      ∑ c ∈ Cs, ∑ l ∈ Ls, ∑ k ∈ bandNZ T,
        letI : Fact c.val.Prime := ⟨c.property⟩
        ((C:ℂ)^2 * (p:ℂ) / (c.val:ℂ)) * wave T γ k *
          ampMix (a * (k:ZMod p)) l c.val P R M α β)
    (hv : ‖ampSum a Cs Ls C P R M T α β γ D‖ ≤
        ((Cs.card:ℝ)*Ls.card)*(C^2*p*((p:ℝ)-1))*V) :
    ‖∑ l ∈ Ls, (ampTriple a P R T α β γ +
        ampTriple a (P*l) (R/l) T (α/l) (β*l) γ)‖ ≤
      (Ls.card:ℝ) * (V + 10^8*(p:ℝ)*M*T/L) := by
  have hT := h.hT
  have hL := h.hL
  have hM := h.hM
  have hC := h.hC
  have hp' : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hK : 0 < C^2 * p * ((p:ℝ)-1) :=
    mul_pos (by positivity) (sub_pos.mpr hp')
  have hcard : ((bandNZ T).card:ℝ) ≤ 6*T :=
    (Nat.cast_le.mpr (show (bandNZ T).card ≤ (band T).card from card_erase_le)).trans (band_card_le (by linarith))
  have hcost : ((bandNZ T).card:ℝ) * (2 * (10^6 * (p:ℝ)*M/L)) ≤
      10^8 * (p:ℝ)*M*T/L := by
    calc
      _ ≤ 6*T * (2 * (10^6 * (p:ℝ)*M/L)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (12*10^6) * (p:ℝ)*M*T/L := by ring
      _ ≤ _ := by gcongr; norm_num
  let F (c : AmpPrime) (l : ℕ) (k : ℤ) : ℂ :=
    letI : Fact c.val.Prime := ⟨c.property⟩
    ((C:ℂ)^2 * (p:ℂ) / (c.val:ℂ)) * wave T γ k * ampMix (a * (k:ZMod p)) l c.val P R M α β
  let G (l : ℕ) (k : ℤ) : ℂ :=
    wave T γ k * (ampPair (a * (k:ZMod p)) P R α β +
      ampPair (a * (k:ZMod p)) (P*l) (R/l) (α/l) (β*l))
  rw [he] at hv
  refine compare_finish Cs Ls hCs hK (fun c l => ∑ k ∈ bandNZ T, F c l k)
    (fun l => ampTriple a P R T α β γ + ampTriple a (P*l) (R/l) T (α/l) (β*l) γ) ?_ hv
  intro c hc l hl
  have : Fact c.val.Prime := ⟨c.property⟩
  have hc1 := (h.hc c hc).1
  obtain ⟨hprime,h1,h2⟩ := h.hl l hl
  have hg : ampTriple a P R T α β γ + ampTriple a (P*l) (R/l) T (α/l) (β*l) γ =
      ∑ k ∈ bandNZ T, G l k := by
    simp only [G, ampTriple, mul_add, sum_add_distrib]
  rw [hg]
  refine le_trans (compare_sum (bandNZ T) (F c l) (G l) ?_) (mul_le_mul_of_nonneg_left hcost hK.le)
  intro k _
  have hd := amp_detect hP hR h.hM hm h.hL hprime h1 h2 hp (h32.trans_le hc1)
    (hML.trans hc1) (a * (k:ZMod p)) α β
  have hs := amp_split hP hR h.hM hm h.hL hprime h1 h2 hp (a * (k:ZMod p)) α β
  exact compare_atom C hd hs (norm_wave_le_one (by linarith : 0 < T) γ k)

end Dwork.FKM
