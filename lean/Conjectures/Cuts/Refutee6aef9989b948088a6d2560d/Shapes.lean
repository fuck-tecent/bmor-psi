import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Basic
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FourSquares
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.HeightCore

/- The local input and archimedean comparison below adapt
   OAI/NumberTheory/Beal/Cyclic/Rational.lean, openai/math
   d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Here the square summands allow the two ratios r and -1/r to lie
   in a single two-element inverse-stable envelope. -/
noncomputable section
namespace Transfer939.Squares
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Fiber

variable {p : Nat.Primes} {x : PadicAlgCl p.val} {q g m : ℝ}

private theorem near_inv (b : Bool) (hm : 0 < m)
    (hx : JBound (x - ε b) m (m - 1)) : JBound (x⁻¹ - ε b) m (m - 1) := by
  have u := (exact_eps p.val b).add_of_lt hx hm
  rw [add_sub_cancel] at u
  have v : JExact x 0 (0-1) := u.mono (le_min (by norm_num) (by linarith))
  have d := hx.div_loss v
  rw [sub_zero] at d
  have ne := v.val.ne
  cases b
  · rw [show x⁻¹ - ε false = (x - ε false)/x by simp [ε, add_div, ne, add_comm]]
    exact d
  · rw [show x⁻¹ - ε true = -((x - ε true)/x) by simp [ε, sub_div, ne]]
    exact d.neg

theorem local_inv {s : Shape} (h : s.Local p q x g) : s.Local p q x⁻¹ g := by
  cases h with
  | inactive h hd hg => exact .inactive h.inv_loss hd (by rwa [abs_neg])
  | active b c d h hm hc hd hd₀ hdc hg =>
    exact .active b c d (near_inv b (by linarith [s.wild_nonneg p.val,s.vd_nonneg p.val]) h)
      hm hc hd hd₀ hdc hg
  | light b h hm hg =>
    exact .light b (near_inv b (by linarith [s.wild_nonneg p.val,s.vd_nonneg p.val]) h) hm hg

private theorem smallBudget :
    log 2 + budget four.q ≤ 0 := by
  have he := expense_four
  rw [expense, totalLoss, d_four, Nat.cast_one, mul_one] at he
  have eq : four.s.delta = log 2 := by
    change log (sqrt (4 - (0:ℝ)^2)) = log 2
    norm_num
  rw [eq, show log 4 = log 2 + log 2 from by
     rw [← log_mul (by norm_num) (by norm_num)]; norm_num] at he
  linarith [log_two_gt_d9, le_max_right (0:ℝ) (log 2 + log 2 + budget four.q)]

variable {T U V : ℕ}

def mult (p : Nat.Primes) (n : ℕ) : ℝ := n.factorization p.val

private theorem mult_lower (f : Full 4 U) :
    mult p U = 0 ∨ 4 ≤ mult p U := by
  by_cases h : p.val ∣ U
  · right
    unfold mult
    exact_mod_cast f _ p.property h
  · left
    simp [mult, Nat.factorization_eq_zero_of_not_dvd h]

private theorem pays (p : Nat.Primes) (pos : 0 < U) (f : Full 4 U) :
    four.Pays (U : PadicAlgCl p.val) (mult p U) 0 := by
  have one : JExact (U : PadicAlgCl p.val) (mult p U) (mult p U - 1) := by
    rw [mult, Nat.factorization_def _ p.property]
    exact JExact.natCast pos.ne'
  refine ⟨by unfold mult; positivity, one, ?_⟩
  rcases mult_lower (p := p) f with he | he
  · simpa [he] using (JBound.natCast U).exact one.val
  · exact one.mono (by rw [d_four]; linarith)

private theorem inputs (p : Nat.Primes) (h : PrimitiveSum T U V)
    (ft : Full 4 T) (fu : Full 4 U) (fv : Full 4 V) (he : T = U+V) :
    four.Input 4 0.54638 (U : PadicAlgCl p.val) (-(V:PadicAlgCl p.val))
      (0.54638 * mult p T) := by
  have cop : min (mult p U) (mult p V) = 0 := by
    unfold mult
    rw [← Nat.cast_min]
    change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℝ) = 0)
    rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
    simp
  refine .mk (pays p h.b_pos fu) (pays p h.c_pos fv).neg cop ?_
    (mult_lower (p := p) ft) le_rfl (by simp)
  rw [sub_neg_eq_add, ← Nat.cast_add, ← he, mult, Nat.factorization_def _ p.property]
  exact JExact.natCast h.a_pos.ne'

def saving (p : Nat.Primes) (T : ℕ) :=
  0.54638 * mult p T - if p.val = 2 then 1 else 0

private theorem local_pair (p : Nat.Primes) (h : PrimitiveSum T U V)
    (ft : Full 4 T) (fu : Full 4 U) (fv : Full 4 V) (he : T = U+V)
    (a b : PadicAlgCl p.val) (ha : a^2 = U) (hb : b^2 = -(V : PadicAlgCl p.val)) :
    ∃ d : Bool → ℝ, (∀ i, square.Local p four.q ((bif i then a else -b) /
      (bif i then b else a)) (d i) ∧
      square.padMin (bif i then a else -b) (bif i then b else a) ≤ 0) ∧
      (Fintype.card Bool:ℝ) * saving p T ≤ ∑ i, (d i + square.padMin
        (bif i then a else -b) (bif i then b else a)) := by
  have hi := inputs p h ft fu fv he
  have hm : square.padMin a b = 0 := hi.padMin ha hb
  have hm' : square.padMin (-b) a = 0 := by
    rw [← hm, padMin, padMin, min_comm]
    simp [padVal]
  obtain ⟨u,v,hu,hv,hg⟩ := hi.gain valid_four (r := a/b) (by
    change (a/b)^2 = _
    rw [div_pow, ha, hb])
  have hv' : square.Local p four.q (-(a/b)) v := hv
  refine ⟨fun i => bif i then u else v, ?_, ?_⟩
  · rintro (_|_)
    · refine ⟨?_,hm'.le⟩
      simpa [neg_div] using local_inv hv'
    · exact ⟨hu,hm.le⟩
  · simp only [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      hm,hm', add_zero]
    simpa [saving, loss, s, vd, wild, n] using hg

private theorem reducedEnvelope (w r : Qbar)
    (hr : r ≠ 0) (h2 : r^2 ≠ 1)
    (he : ∀ σ : Qbar →+* Qbar, (σ w = w → σ r = r) ∧ (σ w ≠ w → σ r = -r)) :
    ∃ R : Finset Qbar, R.card ≤ 2 ∧ r ∈ R ∧ -r⁻¹ ∈ R ∧ inverseStable w R ∧
      ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  classical
  refine ⟨{r,-r⁻¹}, Finset.card_insert_le .. |>.trans ?_, by simp, by simp, ?_, ?_⟩
  · simp
  · intro t ht σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl <;>
      constructor <;> intro h <;> first | simp [(he σ).1 h] | simp [(he σ).2 h]
  · intro t ht
    have h1 : r ≠ 1 := fun h => h2 (by simp [h])
    have h1' : r ≠ -1 := fun h => h2 (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨hr,h1,h1'⟩
    · simpa [neg_eq_iff_eq_neg,inv_eq_iff_eq_inv] using And.intro hr (And.intro h1' h1)

private theorem archUpper {a b : ℂ} (he : T = U+V)
    (ha : a^2 = U) (hb : b^2 = -(V : ℂ)) (hu : 0 < U) :
    log (‖a‖ ^ ((2:ℝ)/square.n) + ‖b‖ ^ ((2:ℝ)/square.n)) ≤ (log 2 + log T)/2 := by
  have ea : ‖a‖^2 = U := by rw [← norm_pow, ha]; simp
  have eb : ‖b‖^2 = V := by rw [← norm_pow, hb]; simp
  rw [show (2:ℝ)/square.n = 1 by norm_num [n], Real.rpow_one, Real.rpow_one,
    ← log_mul (by norm_num) (by rw [he]; positivity), ← log_sqrt (by positivity)]
  have na : a ≠ 0 := fun ah => by
    rw [ah,zero_pow (by decide)] at ha
    exact (Nat.cast_ne_zero.mpr hu.ne') ha.symm
  refine log_le_log (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr na) (norm_nonneg _)) ?_
  rw [he,Nat.cast_add]
  exact le_sqrt_of_sq_le (by linarith [sq_nonneg (‖a‖ - ‖b‖)])

private theorem reduceBound {w a b : Qbar} (hw : square.Root w)
    (ha : a^2 = U) (hb : b^2 = -(V:Qbar))
    (h : PrimitiveSum T U V) (ft : Full 4 T) (fu : Full 4 U) (fv : Full 4 V)
    (he : T = U+V)
    (hgal : ∀ σ : Qbar →+* Qbar, (σ w = w → σ (a/b) = a/b) ∧
      (σ w ≠ w → σ (a/b) = -(a/b)))
    (big : 9 ≤ (log 2 + log T)/2) :
    0.54638 * log T ≤ (log 2 + log T)/2 + 2 * log 2 := by
  have hu := h.b_pos
  have hv := h.c_pos
  have nU : (U:Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have nV : (V:Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have nnV : -(V:Qbar) ≠ 0 := neg_ne_zero.mpr nV
  have hne : a/b ≠ 0 := div_ne_zero
    (by intro hn; rw [hn,zero_pow (by decide)] at ha; exact nU ha.symm)
    (by intro hn; rw [hn,zero_pow (by decide)] at hb; exact nnV hb.symm)
  have h2 : (a/b)^2 ≠ 1 := by
    intro hbad
    rw [div_pow,ha,hb,div_eq_iff nnV,one_mul] at hbad
    have zero : ((U+V:ℕ):Qbar)=0 := by rw [Nat.cast_add,hbad,neg_add_cancel]
    exact (Nat.cast_ne_zero.mpr (Nat.add_pos_left hu V).ne') zero
  obtain ⟨R, hcard, mem, mem', hs, hr⟩ := reducedEnvelope w (a/b) hne h2 hgal
  let A (i : Bool) := bif i then a else -b
  let B (i : Bool) := bif i then b else a
  have hm : ∀ i, A i / B i ∈ R := by
    rintro (_|_)
    · simpa [A,B,neg_div] using mem'
    · exact mem
  have hg : HasPrimeSum (fun p => saving p T) (0.54638 * log T - log 2) :=
    ((HasPrimeSum.factorization T).const_mul _).sub HasPrimeSum.two
  have glob := global_of_spectral @Spectral.inequality localBridge
  have upper := glob square w R A B four.q ((log 2 + log T)/2) _ _ hw hs hr hm
    four.one_lt_q hg.fin HasPrimeSum.zero.fin
  have arch : ∀ i (σ : Qbar →+* ℂ),
      log (‖σ (A i)‖ ^ ((2:ℝ)/square.n) + ‖σ (B i)‖ ^ ((2:ℝ)/square.n)) ≤
      (log 2 + log T)/2 := by
    intro i σ
    have hh := archUpper (a := σ a) (b := σ b) he (by rw [← map_pow, ha, map_natCast])
      (by rw [← map_pow, hb, map_neg, map_natCast]) hu
    cases i
    · simpa [A,B,add_comm] using hh
    · exact hh
  specialize upper arch (fun p σ => by
    have hA (i : Bool) : σ (A i) = (bif i then σ a else -σ b) := by cases i <;> simp [A]
    have hB (i : Bool) : σ (B i) = (bif i then σ b else σ a) := by cases i <;> rfl
    simp only [hA,hB]
    exact local_pair p h ft fu fv he (σ a) (σ b)
      (by rw [← map_pow, ha, map_natCast]) (by rw [← map_pow, hb, map_neg, map_natCast]))
    (by rwa [HasPrimeSum.zero.eq, add_zero])
  have neR : 0 < R.card := Finset.card_pos.mpr ⟨_,mem⟩
  have ratio : (square.n : ℝ) * R.card / 2 = R.card := by norm_num [n]
  have lb : log (R.card : ℝ) ≤ log 2 := log_le_log (by positivity) (by exact_mod_cast hcard)
  have low : log (R.card:ℝ) + budget four.q ≤ 0 := by linarith [smallBudget]
  have delt : square.delta = log 2 := by
    change log (sqrt (4 - (0:ℝ)^2)) = log 2
    norm_num
  rw [hg.eq, ratio, max_eq_left low, delt] at upper
  linarith

theorem sum_squares_lt (h : PrimitiveSum T U V)
    (ft : Full 4 T) (fu : Full 4 U) (fv : Full 4 V)
    (he : T = U+V) (su : ∃ x : ℕ, x^2 = U) (sv : ∃ y : ℕ, y^2 = V) :
    T < 2^54 := by
  by_contra! ge
  have lo : 54 * log 2 ≤ log T := by
    have hh := log_le_log (by positivity : (0:ℝ) < 2^54)
      (by exact_mod_cast ge : (2:ℝ)^54 ≤ T)
    rw [log_pow] at hh
    exact_mod_cast hh
  obtain ⟨w, hw⟩ := square.exists_root Qbar
  obtain ⟨x,hx⟩ := su
  obtain ⟨y,hy⟩ := sv
  have hsq : w^2 = -1 := by
    simp [Root,e] at hw
    linear_combination hw
  have ex : (x:Qbar)^2 = U := by exact_mod_cast hx
  have ey : (w*(y:Qbar))^2 = -(V:Qbar) := by rw [mul_pow, hsq, neg_one_mul,← Nat.cast_pow,hy]
  have r := reduceBound hw ex ey h ft fu fv he (fun σ => by
      constructor
      · intro h
        simp [h]
      · intro h
        have hw' : σ w = -w := by simpa [e] using (hw.cases (hw.map σ)).resolve_left h
        simp [hw', div_neg]) (by linarith [log_two_gt_d9])
  linarith [log_two_gt_d9]


private theorem squareDiffSigned (x y : ℕ) (xp : 0<x) (yp : 0<y) (ne : x≠y)
    (cop : Nat.Coprime x y) (s : Bool)
    (g : Nat.Primes → ℝ) (G : ℝ) (hg : HasPrimeSum g G)
    (hl : ∀ p : Nat.Primes, square.Local p four.q
      (bif s then ((x:PadicAlgCl p.val)/y) else -((x:PadicAlgCl p.val)/y)) (g p))
    (big : 9 ≤ log ((x:ℝ)+y)) :
    G ≤ log ((x:ℝ)+y)+log 2 := by
  classical
  obtain ⟨w, hw⟩ := square.exists_root Qbar
  let a : Qbar := bif s then x else -(x:Qbar)
  let b : Qbar := y
  have ax : a^2 = ((x^2:ℕ):Qbar) := by cases s <;> simp [a]
  have nx : (x:Qbar) ≠ 0 := Nat.cast_ne_zero.mpr xp.ne'
  have ny : b ≠ 0 := Nat.cast_ne_zero.mpr yp.ne'
  have hn : a/b ≠ 0 := div_ne_zero (by cases s <;> simp [a,nx]) ny
  have hs : (a/b)^2 ≠ 1 := by
    intro he
    rw [div_pow,div_eq_iff (pow_ne_zero _ ny),one_mul,ax] at he
    unfold b at he
    rw [← Nat.cast_pow,Nat.cast_inj] at he
    exact ne (by nlinarith)
  have h₁ : a/b ≠ 1 := fun h => hs (by simp [h])
  have h₂ : a/b ≠ -1 := fun h => hs (by simp [h])
  let R : Finset Qbar := {a/b,(a/b)⁻¹}
  have hr : inverseStable w R := by
    intro t ht σ
    have hf : σ (a/b) = a/b := by cases s <;> simp [a,b]
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl|rfl <;> simp only [map_inv₀,hf,inv_inv] <;> tauto
  have ok : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    intro t ht
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ⟨hn,h₁,h₂⟩
    · generalize a/b = r at hn h₁ h₂ ⊢
      simpa [inv_eq_iff_eq_inv] using And.intro hn (And.intro h₁ h₂)
  have hcard : R.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have mem : a/b ∈ R := by simp [R]
  have glob := global_of_spectral @Spectral.inequality localBridge
  have upper := glob square w R (fun _ : Unit => a) (fun _ => b) four.q
    (log ((x:ℝ)+y)) _ _ hw hr ok (fun _ => mem) four.one_lt_q hg.fin HasPrimeSum.zero.fin
  specialize upper (by
    intro i σ
    cases s <;> simp [n,a,b]) (fun p σ => by
      have hm : square.padMin (σ a) (σ b) = 0 := by
        have hcop : min (mult p x) (mult p y) = 0 := by
          unfold mult
          rw [← Nat.cast_min]
          change ((((x.factorization ⊓ y.factorization) : ℕ →₀ ℕ) p.val : ℝ) = 0)
          rw [← Nat.factorization_gcd xp.ne' yp.ne', cop.gcd_eq_one]
          simp
        have pad (t : ℕ) (ht : 0<t) : padVal (t : PadicAlgCl p.val) = mult p t := by
          rw [mult,Nat.factorization_def _ p.property]
          exact (JExact.natCast ht.ne').padVal
        have pa : padVal (σ a) = mult p x := by
          rw [← pad _ xp]
          cases s <;> simp [a,padVal]
        have pb : padVal (σ b) = mult p y := by simp [b,pad _ yp]
        rw [padMin,pa,pb,hcop,mul_zero]
      refine ⟨fun _ => g p, ?_, ?_⟩
      · intro i
        refine ⟨?_,hm.le⟩
        have h := hl p
        cases s <;> simpa [a,b,neg_div] using h
      · simp [hm])
    (by rwa [HasPrimeSum.zero.eq,add_zero])
  have nonempty : 0 < R.card := Finset.card_pos.mpr ⟨_,mem⟩
  have ratio : (square.n : ℝ) * R.card / 2 = R.card := by norm_num [n]
  have lb : log (R.card:ℝ) ≤ log 2 := log_le_log (by positivity) (by exact_mod_cast hcard)
  have low : log (R.card:ℝ) + budget four.q ≤ 0 := by linarith [smallBudget]
  have delt : square.delta = log 2 := by
    change log (sqrt (4 - (0:ℝ)^2)) = log 2
    norm_num
  rwa [hg.eq,ratio,max_eq_left low,delt,add_zero] at upper

theorem squareDiffNeg (x y : ℕ) (xp : 0<x) (yp : 0<y) (ne : x≠y)
    (cop : Nat.Coprime x y) (g : Nat.Primes → ℝ) (G : ℝ) (hg : HasPrimeSum g G)
    (hl : ∀ p : Nat.Primes, square.Local p four.q (-((x:PadicAlgCl p.val)/y)) (g p))
    (big : 9 ≤ log ((x:ℝ)+y)) :
    G ≤ log ((x:ℝ)+y)+log 2 :=
  squareDiffSigned x y xp yp ne cop false g G hg hl big

theorem squareDiffPos (x y : ℕ) (xp : 0<x) (yp : 0<y) (ne : x≠y)
    (cop : Nat.Coprime x y) (g : Nat.Primes → ℝ) (G : ℝ) (hg : HasPrimeSum g G)
    (hl : ∀ p : Nat.Primes, square.Local p four.q ((x:PadicAlgCl p.val)/y) (g p))
    (big : 9 ≤ log ((x:ℝ)+y)) :
    G ≤ log ((x:ℝ)+y)+log 2 :=
  squareDiffSigned x y xp yp ne cop true g G hg hl big

end Transfer939.Squares
end

namespace Ref939

theorem Full.beal {m : ℕ} (h : Full m) : OAI.NumberTheory.Beal.Full 4 m :=
  fun p hp hd => (hp.pow_dvd_iff_le_factorization h.1.ne').mp (h.2 p hp hd)

variable {a b c : ℕ}

theorem Sum.primitive (s : Sum a b c) : OAI.NumberTheory.Beal.PrimitiveSum a b c := by
  refine ⟨s.fa.1,s.fb.1,s.fc.1,s.cop,?_,?_,Or.inr (Or.inr s.eq.symm)⟩
  · rw [← s.eq]
    exact Nat.coprime_add_self_right.mpr s.cop.symm
  · rw [← s.eq]
    exact Nat.coprime_self_add_right.mpr s.cop

theorem Sum.weight (s : Sum a b c) (f : Form c) :
    c^5 * f.v^11 * f.w^21 * f.z^29 < 2^(if 2 ∣ c then 306 else 369 : ℕ) :=
  P939.Height.weighted_tight s.primitive.cab s.eq s.fa.beal s.fb.beal
    f.eq f.hu f.hv f.hw f.hz

theorem Form.min_weight (f : Form c) : c^5 ≤ c^5*f.v^11*f.w^21*f.z^29 :=
  le_trans (Nat.le_mul_of_pos_right _ (pow_pos f.hv _))
    (le_trans (Nat.le_mul_of_pos_right _ (pow_pos f.hw _))
      (Nat.le_mul_of_pos_right _ (pow_pos f.hz _)))

theorem Sum.caps (s : Sum a b c) : c < 2^74 ∧ (2 ∣ c → c < 2^62) := by
  obtain ⟨f⟩ := s.fc.canonical
  have h := lt_of_le_of_lt f.min_weight (s.weight f)
  by_cases h2 : 2 ∣ c
  · rw [ite_eq_left h2] at h
    have lt : c < 2^62 := by
      by_contra! hi
      exact (by decide +kernel : ¬ (2^62:ℕ)^5 < 2^306) ((Nat.pow_le_pow_left hi 5).trans_lt h)
    exact ⟨by omega,fun _ => lt⟩
  · rw [ite_eq_right h2] at h
    refine ⟨?_,fun he => (h2 he).elim⟩
    by_contra! hi
    exact (by decide +kernel : ¬ (2^74:ℕ)^5 < 2^369) ((Nat.pow_le_pow_left hi 5).trans_lt h)

theorem Form.one (f : Form c) (h : f.v*f.z ≤ 1) : f.v = 1 ∧ f.z = 1 := by
  have hv := f.hv
  have hz := f.hz
  have a := Nat.le_mul_of_pos_right f.v hz
  have b := Nat.le_mul_of_pos_left f.z hv
  omega

def Form.base (f : Form c) : ℕ := f.w^3*f.u^2

theorem Form.square (f : Form c) (h : f.v*f.z ≤ 1) : f.base^2=c := by
  have he := f.eq
  obtain ⟨hv,hz⟩ := f.one h
  simp only [hv,hz,one_pow,one_mul,mul_one] at he
  exact Eq.trans (by unfold base; ring) he

theorem Sum.square_pair (s : Sum a b c) (f : Form c) (h : f.v*f.z ≤ 1)
    {t : ℕ} (ht : t^2=a) : Roots.Pair := by
  let v := f.base
  have hv : v^2=c := f.square h
  have lt : v < 2^37 := by
    by_contra! hi
    have l := s.caps.1
    exact l.not_ge ((show 2^74=(2^37:ℕ)^2 by decide).le.trans
      ((Nat.pow_le_pow_left hi _).trans_eq hv))
  have wt := s.weight f
  obtain ⟨ev,ez⟩ := f.one h
  simp only [ev,ez,one_pow,mul_one] at wt
  have eq2 : 2 ∣ c ↔ 2 ∣ v := by
    rw [← hv]
    exact ⟨Nat.prime_two.dvd_of_dvd_pow,fun hd => dvd_pow hd (by decide)⟩
  have et : v^10=c^5 := by rw [← hv,← pow_mul]
  have weight : v^10*f.w^21 < Roots.cap v := by
    rw [et]
    by_cases even : 2 ∣ v
    · rw [Roots.cap_even (by omega)]
      rwa [ite_eq_left (eq2.mpr even)] at wt
    · rw [Roots.cap_odd (by omega)]
      rwa [ite_eq_right (mt eq2.mp even)] at wt
  have s' : Sum (t^2) b (v^2) := by rwa [ht,hv]
  exact Roots.split s' f.hw f.hu rfl lt weight

theorem Sum.addends_sq (s : Sum a b c) (fa : Form a) (fb : Form b)
    (ha : fa.v*fa.z ≤ 1) (hb : fb.v*fb.z ≤ 1) : c < 2^54 :=
  Transfer939.Squares.sum_squares_lt s.primitive.cab s.fc.beal s.fa.beal s.fb.beal
    s.eq.symm ⟨_,fa.square ha⟩ ⟨_,fb.square hb⟩

end Ref939

namespace Ref939

open Real P939.Enhanced

variable {a b c k : ℕ}

theorem Form.single (f : Form c) (h : f.v*f.w*f.z ≤ 1) :
    f.v = 1 ∧ f.w = 1 ∧ f.z = 1 ∧ f.u^4 = c := by
  have hv := f.hv
  have hw := f.hw
  have hz := f.hz
  have l := Nat.le_mul_of_pos_right f.v hw
  have j := Nat.le_mul_of_pos_left f.w hv
  have i := Nat.le_mul_of_pos_right (f.v*f.w) hz
  have x := Nat.le_mul_of_pos_left f.z (Nat.mul_pos hv hw)
  have v : f.v=1 := by omega
  have w : f.w=1 := by omega
  have z : f.z=1 := by omega
  exact ⟨v,w,z,by simpa only [v,w,z,one_pow,one_mul] using f.eq⟩

private theorem log_floor (h : 2^k ≤ c) : k * log 2 ≤ log c := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

theorem Sum.sharp (s : Sum a b c) (f : Form c) (lo : 2^26 ≤ c) :
    0.04638*log c + 0.106*log (f.v*f.w*f.z:ℕ) +
      ((penaltyBits c : ℝ)/151)*log 2 ≤ 2.020 + log 2 / 2 := by
  have ha := s.fa.1
  have hb := s.fb.1
  have hm := log_floor lo
  push_cast at hm
  have arch : log (√(a:ℝ) + √(b:ℝ)) ≤ (log 2 + log c)/2 := by
    rw [← log_mul (by norm_num) (by positivity),← log_sqrt (by positivity),
      ← s.eq,Nat.cast_add]
    apply log_le_log (by positivity)
    apply le_sqrt_of_sq_le
    linarith only [sq_nonneg (√(a:ℝ)-√(b:ℝ)),sq_sqrt (Nat.cast_nonneg a),
      sq_sqrt (Nat.cast_nonneg b)]
  have top := max_le (by linarith only [hm,log_two_gt_d9] :
      (9:ℝ) ≤ (log 2 + log c)/2) arch
  have m := weighted s.primitive.cab s.fa.beal s.fb.beal f.eq f.hu f.hv f.hw f.hz
  have := f.hv
  have := f.hw
  have := f.hz
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith only [top,m,log_natCast_nonneg f.w,log_natCast_nonneg f.z]

private theorem five (f : Form c) (h : 32 ∣ c) (nh : ¬ 64 ∣ c) : 2 ≤ f.v*f.w*f.z := by
  by_contra! small
  have eq := (f.single (by omega)).2.2.2
  have pos := f.hu
  rw [← eq] at h nh
  have he : 5 ≤ (f.u^4).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h
  have hn : ¬ 6 ≤ (f.u^4).factorization 2 :=
    fun u => nh ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr u)
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he hn
  omega

theorem Sum.odd_top (s : Sum a b c) (lo : 2^57 ≤ c) : c % 2 = 1 := by
  obtain ⟨f⟩ := s.fc.canonical
  have ht := s.sharp f (by omega)
  have hl := log_floor lo
  push_cast at hl
  by_contra! other
  have hh : 2 ∣ c := by omega
  by_cases h : 32 ∣ c ∧ ¬ 64 ∣ c
  · have hp : 103 ≤ penaltyBits c := by
      unfold penaltyBits
      split_ifs <;> omega
    have p : (103:ℝ) ≤ penaltyBits c := by exact_mod_cast hp
    have pp := mul_le_mul_of_nonneg_right p (by linarith [log_two_gt_d9] : 0 ≤ log 2)
    have ht' : log 2 ≤ log (f.v*f.w*f.z:ℕ) :=
      log_le_log (by norm_num) (by exact_mod_cast five f h.1 h.2)
    linarith only [hl,ht,ht',pp,log_two_gt_d9]
  · have hp : 124 ≤ penaltyBits c := by
      unfold penaltyBits
      split_ifs <;> omega
    have p : (124:ℝ) ≤ penaltyBits c := by exact_mod_cast hp
    have pp := mul_le_mul_of_nonneg_right p (by linarith [log_two_gt_d9] : 0 ≤ log 2)
    linarith only [hl,ht,pp,log_natCast_nonneg (f.v*f.w*f.z),log_two_gt_d9]

theorem Sum.pure_top (s : Sum a b c) (lo : 2^70 ≤ c) (f : Form c) :
    f.v = 1 ∧ f.w = 1 ∧ f.z = 1 ∧ f.u^4=c := by
  apply f.single
  by_contra! big
  have odd := s.odd_top (by omega)
  have ge : 3 ≤ f.v*f.w*f.z := by
    by_contra! q
    have dv := f.support
    rw [show f.v*f.w*f.z = 2 by omega] at dv
    omega
  have ht := s.sharp f (by omega)
  have hl := log_floor lo
  push_cast at hl
  have k : log 3 ≤ log (f.v*f.w*f.z:ℕ) := log_le_log (by norm_num) (by exact_mod_cast ge)
  have p : 0 ≤ ((penaltyBits c:ℝ)/151)*log 2 :=
    mul_nonneg (by positivity) (by linarith only [log_two_gt_d9])
  linarith only [ht,hl,k,p,log_two_gt_d9,log_three_gt_d9]

end Ref939
