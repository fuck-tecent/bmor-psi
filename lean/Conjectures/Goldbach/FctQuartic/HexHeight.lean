import Conjectures.Goldbach.FctQuartic.HexFinite
import Conjectures.Goldbach.FctQuartic.Height
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

noncomputable section
namespace Quartic.Hex
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

variable {X Y : ℤ} {A J C n : ℕ} {r u : ℝ}

lemma arch_bound (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = C) {a b x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y)
    (ha : a^2=y+x) (hb : b^2=y-x) :
    log (‖a‖ ^ ((2:ℝ)/hex.n) + ‖b‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 6 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow,hx,← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow,hy,← hY]; simp
  have hp : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul,← sq_sub_sq,hy,hx,← Int.cast_sub,hd]; simp
  have hpos : 0 < ‖a‖ := by
    have he : 0 < ‖y+x‖ := pos_of_mul_pos_left (by rw [hp]; exact_mod_cast h.c_pos) (norm_nonneg _)
    rw [←ha,norm_pow] at he
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h0; rw [← h0] at he; norm_num at he)
  have hh : ((‖a‖^2+‖b‖^2)/2)^2 = (max A (max J C) : ℕ) := by
    rw [← norm_pow,← norm_pow,ha,hb]
    have he : (A:ℝ)+J+C = 2*(max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A+J+C = 2*max A (max J C))
    have hl := parallelogram_law_with_norm ℂ y x
    rw [hpx,hpy] at hl
    linear_combination hl/4 + hp/2 + he/2
  have hconc := (concaveOn_rpow (p := (1:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (sq_nonneg ‖a‖)) (Set.mem_Ici.mpr (sq_nonneg ‖b‖))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, ← rpow_natCast_mul (norm_nonneg _)] at hconc
  rw [← mul_add, show ∀ x : ℝ, 1/2*x=x/2 by intro;ring] at hconc
  rw [logHt, ← hh, log_pow, show ((2:ℕ):ℝ)*log ((‖a‖^2+‖b‖^2)/2)/6 =
    1/3 * log ((‖a‖^2+‖b‖^2)/2) by push_cast; ring, ← log_rpow (by positivity),
    ← log_mul (by norm_num) (by positivity)]
  apply log_le_log (by positivity)
  rw [show (2:ℝ) / hex.n = ((2:ℕ):ℝ) * (1/3) by norm_num [n]]
  rw [show (1:ℝ)/2*‖a‖^2+1/2*‖b‖^2=(‖a‖^2+‖b‖^2)/2 by ring] at hconc
  linarith

lemma overhead : log 2 + hex.delta + max 0 (log 6 + budget (7/2)) + log 3/2 ≤ 2.936 := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7^2/(2*5^2))
  rw [log_div (by norm_num) (by norm_num),log_pow,log_mul (by norm_num) (by norm_num),
    log_pow] at hl
  push_cast at hl
  rw [delta,show 4-(hex.e:ℝ)^2 = 3 by norm_num [e],log_sqrt (by norm_num),budget,
    show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num),
    show (7:ℝ)/2-1=5/2 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num)]
  rcases le_total 0 (log 2+log 3+(2* (log 7-log 2)+
      2*(7/2/(5/2)*(log 7-log 2)-(log 5-log 2))-4.83)) with h|h
  · rw [max_eq_right h]
    linarith [log_two_gt_d9,log_two_lt_d9,log_three_lt_d9,log_five_lt_d9,log_five_gt_d9]
  · rw [max_eq_left h];linarith [log_two_lt_d9,log_three_lt_d9]

theorem log_bound (h : Data u A J C) :
    0.20865*log A ≤ max (logHt A J C / 6) 9 + 2.936 + (1+u)*log 2 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := signed h.sum
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (y+x) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (y-x) (by decide : 0 < 2)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  obtain ⟨S,card,mem,stable,avoid⟩ := envelope ω hx hy
    (by have := h.sum.a_pos; omega) (by have := h.sum.b_pos; omega)
    (by have := h.sum.c_pos; omega)
  obtain ⟨R,cr,sr,ar,mr⟩ := enlarge ω S card stable avoid
  have inside (i : Bool) : sign a i / b ∈ R := by
    apply mr
    rw [div_pow,hb,show (sign a i)^2=a^2 by cases i <;> simp [sign],ha]
    exact mem
  let L := max (logHt A J C / 6) 9
  have hs := (((HasPrimeSum.factorization A).const_mul 0.20865).sub (HasPrimeSum.two.const_mul (1+u))).sub (HasPrimeSum.three.div_const 2)
  have hc := HasPrimeSum.two.div_const 3
  have hg := global_of_spectral @Spectral.inequality localBridge
  have hi : primeSum (fun p => 0.20865*(A.factorization p.val:ℝ)-(1+u)*w p-w3 p/2) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n:ℝ)*R.card/2)+budget (7/2)) := by
    refine hg hex ω R (sign a) (fun _ => b) (7/2) _ _ (fun p => w p/3)
      hω sr ar inside (by norm_num) hs.fin hc.fin ?_ ?_ ?_
    · intro i σ
      have he := arch_bound h.sum hX hY hd (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
        (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
      have eq : ‖σ (sign a i)‖ = ‖σ a‖ := by cases i <;> simp [sign]
      rw [eq]
      exact he.trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      obtain ⟨f,g,hf,hg',hcap,ht⟩ := localPair (p:=p) h hX hY hd
        (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
        (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
      have neg : hex.padMin (-(σ a)) (σ b) = hex.padMin (σ a) (σ b) := by
        simp [padMin,padVal]
      refine ⟨fun i => if i then f else g,?_,?_⟩
      · intro i
        cases i
        · simpa [sign,neg_div,neg] using And.intro hg' hcap
        · exact ⟨hf,hcap⟩
      · simp only [Fintype.sum_bool,Fintype.card_bool,sign,ite_true,Bool.false_eq_true,
          ite_false,map_neg,neg,Nat.cast_ofNat]
        linarith
    · change 9 + primeSum (fun p : Nat.Primes => (if p.val=2 then 1 else 0)/3) ≤ log 2 + L
      rw [hc.eq]
      have : 9 ≤ L := le_max_right ..
      linarith [log_two_gt_d9]
  unfold w w3 at hi
  rw [hs.eq] at hi
  have he := overhead
  have hle : log ((hex.n:ℝ)*R.card/2) ≤ log 6 := by
    have hp : 0 < R.card := Finset.card_pos.mpr ⟨_,inside true⟩
    apply log_le_log (by rw [show (hex.n:ℝ) = 3 by norm_num [Shape.n]]; positivity)
    rw [show (hex.n:ℝ) = 3 by norm_num [Shape.n]]
    linarith [show (R.card:ℝ) ≤ 4 by exact_mod_cast cr]
  have hbnd := max_le_max (le_refl (0:ℝ)) (add_le_add hle (le_refl (budget (7/2))))
  change _ ≤ L + _ + _
  linarith

end Quartic.Hex
