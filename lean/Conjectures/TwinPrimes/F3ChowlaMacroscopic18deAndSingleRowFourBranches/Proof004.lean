import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof003
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof001
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof002

/- Sieve05 -/
namespace Chowla05
open Chowla02

/-- Uniformly cover the bounded initial interval, including n=2. -/
theorem initial_log (s : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ n d e : ℕ, 2 ≤ n → n ≤ s →
    ∀ A : Data n d e, ‖A.val‖ ≤ B*(Real.log n/(n:ℝ))^4 := by
  let M := s + divThreshold 1 1 + 20
  have hM : 2 ≤ M := by unfold M; omega
  have hm : 2*(M+1) ≤ 3^(M/1) := by
    simpa only [pow_one] using divPoly 2 1 1 M (by decide) (by unfold M; omega)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨(3:ℝ)^(3*(M/1)) / (Real.log 2 / (M:ℝ))^4,by positivity,?_⟩
  intro n d e hn hn' A
  have hnm : n ≤ M := by unfold M; omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₀ : Real.log 2 / (M:ℝ) ≤ Real.log n / n := by
    have hle : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    exact div_le_div₀ (hlog.le.trans hle) hle hp
      (by exact_mod_cast hnm)
  refine (A.moving_small (M := M) (by decide : 0 < 1) (by unfold M; omega) hnm hm).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ _) (by positivity)

def UpperRange (n d e : ℕ) (C : ℝ) :=
  ∀ A : Data n d e, ‖A.val‖ ≤ C*(Real.log n/(n:ℝ))^4

theorem full_square {σ ε B U : ℝ} {s t : ℕ} (hb : 0 < B) (hu : 0 < U)
    (hbal : ∀ n d e : ℕ, s ≤ n → ε*n ≤ min (d:ℝ) e → Square σ n d e →
      UpperRange n d e B)
    (hunbal : ∀ n d e : ℕ, t ≤ n → min (d:ℝ) e < ε*n → Square σ n d e →
      UpperRange n d e U) : LogBound (Square σ) := by
  obtain ⟨C,hC,hinit⟩ := initial_log (s+t)
  refine ⟨B+U+C,by positivity,?_⟩
  intro n d e hn hs A
  by_cases h : n ≤ s+t
  · exact (hinit n d e hn h A).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rcases le_or_gt (ε*n) (min (d:ℝ) e) with h'|h'
  · exact (hbal n d e (by omega) h' hs A).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (hunbal n d e (by omega) h' hs A).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Chowla05

/- PairSquare05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {M p P x a : R3} {N r l : ℕ} {S : Finset R3}

theorem jet_mod_sq (hi : Irreducible P) (hl : P.natDegree = l)
    (z y : V3 l × V3 l)
    (h : P^2 ∣ (z.1.val^3+X*z.2.val^3)-(y.1.val^3+X*y.2.val^3)) :
    z = y := by
  have aux (u v : V3 l) (hd : P ∣ u.val^3-v.val^3) : u = v := by
    rw [← show (u.val-v.val)^3 = u.val^3-v.val^3 from map_sub (frobenius R3 3) _ _] at hd
    have hdv := hi.prime.dvd_of_dvd_pow hd
    apply Subtype.ext
    by_contra hn
    have h₁ := natDegree_le_of_dvd hdv (sub_ne_zero.mpr hn)
    have h₂ := (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hn)).mpr
      (mem_degreeLT.mp (u-v).property)
    omega
  have h₂ : P ∣ derivative ((z.1.val^3+X*z.2.val^3)-(y.1.val^3+X*y.2.val^3)) := by
    obtain ⟨g,hg⟩ := h
    rw [hg,sq,derivative_mul,derivative_mul]
    exact dvd_add ((dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)).mul_right _)
      ((dvd_mul_right _ _).mul_right _)
  simp only [map_sub,map_add,derivative_mul,jet_derivative_cube,derivative_X,one_mul,
    mul_zero,add_zero,zero_add] at h₂
  have he := aux z.2 y.2 h₂
  rw [he,add_sub_add_right_eq_sub] at h
  exact Prod.ext (aux _ _ ((dvd_pow_self P (by decide : (2:ℕ) ≠ 0)).trans h)) he

def jetStep (p : R3) (z : V3 l × V3 l) : R3 :=
  p*(X*z.1.val^3-X^2*z.2.val^3)

theorem jet_shift (M p x a : R3) (z : V3 l × V3 l) :
    W (M*p) (M*(x+jetStep p z)+a) =
    (M*p)^2*(z.1.val^3+X*z.2.val^3)+W (M*p) (M*x+a) := by
  have h := W_jet_variation p M x a 1 z.1.val z.2.val
  simp only [one_pow,mul_one] at h
  rw [jetStep,mul_pow]
  exact sub_eq_iff_eq_add.mp h

theorem square_jet_unique (hi : Irreducible P) (hl : P.natDegree = l)
    (ha : ¬ P ∣ M*p) (z y : V3 l × V3 l)
    (hz : P^2 ∣ W (M*p) (M*(x+jetStep p z)+a))
    (hy : P^2 ∣ W (M*p) (M*(x+jetStep p y)+a)) : z = y := by
  have hd := dvd_sub hz hy
  rw [jet_shift,jet_shift,add_sub_add_right_eq_sub,← mul_sub] at hd
  have hc : IsCoprime (P^2) ((M*p)^2) := (hi.coprime_iff_not_dvd.mpr ha).pow_left.pow_right
  exact jet_mod_sq hi hl z y (hc.dvd_of_dvd_mul_left hd)

theorem square_jet_card (hS : Box S N) (a : R3) (hi : Irreducible P) (hl : P.natDegree = l)
    (ha : ¬ P ∣ M*p) (hd : p.natDegree+3*l ≤ N) :
    (S.filter fun x => P^2 ∣ W (M*p) (M*x+a)).card * 3^(2*l) ≤ S.card := by
  let _ := boxFintype l
  let J := V3 l × V3 l
  let A (x : R3) := P^2 ∣ W (M*p) (M*x+a)
  have ht (z : J) : (jetStep p z).degree < ↑N :=
    jet_mul_degree hd (jet_base_degree (mem_degreeLT.mp z.1.property) (mem_degreeLT.mp z.2.property))
  have hc : (univ : Finset J).card = 3^(2*l) := by
    unfold J
    rw [card_univ,Fintype.card_prod,degreeLT_card_three,← pow_add,two_mul]
  calc
    _ = ∑ _z : J, (S.filter A).card := by
      rw [sum_const,hc,Nat.nsmul_eq_mul,mul_comm]
    _ = ∑ z : J, (S.filter fun x => A (x+jetStep p z)).card :=
      sum_congr rfl fun z _ => (sharedBad_translate hS (ht z) A).symm
    _ = ∑ x ∈ S, (univ.filter fun z : J => A (x+jetStep p z)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ S, 1 := by
      refine sum_le_sum fun x _ => card_le_one.mpr fun z hz y hy => ?_
      exact square_jet_unique (a := a) (x := x) hi hl ha z y
        (mem_filter.mp hz).2 (mem_filter.mp hy).2
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,mul_one]

end
end Chowla05



namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {M p P x a : R3} {N U L l : ℕ} {S : Finset R3}

def SimpleBand (L U : ℕ) (A F : R3) : Prop :=
  ∀ P ∈ FqtPellet.avoid (W A F) A, L ≤ P.natDegree → P.natDegree ≤ U →
    ¬ P^2 ∣ W A F

def bandExceptions (S : Finset R3) (L U : ℕ) (M a p : R3) : Finset R3 :=
  S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ ¬ SimpleBand L U (M*p) (M*x+a)

def bandAt (S : Finset R3) (M a p : R3) (l : ℕ) : Finset R3 :=
  ((countMonicBox l).filter (fun P => Irreducible P ∧ ¬ P ∣ M*p)).biUnion
    fun P => S.filter fun x => P^2 ∣ W (M*p) (M*x+a)

theorem bandAt_card (hS : Box S N) (M a : R3) (hl : L ≤ l)
    (hd : p.natDegree+3*l ≤ N) :
    (bandAt S M a p l).card * 3^L ≤ S.card := by
  let T := (countMonicBox l).filter (fun P => Irreducible P ∧ ¬ P ∣ M*p)
  let B (P : R3) := S.filter fun x => P^2 ∣ W (M*p) (M*x+a)
  have hT : T.card ≤ 3^l := (card_filter_le _ _).trans_eq (countMonicBox_card _)
  have ht (P : R3) (hp : P ∈ T) : (B P).card*3^(2*l) ≤ S.card := by
    obtain ⟨h₀,hi,ha⟩ := mem_filter.mp hp
    exact square_jet_card hS a hi ((countMonicBox_mem _ _).mp h₀).2 ha hd
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^l)).mp
  rw [mul_assoc,← pow_add]
  calc
    _ ≤ (∑ P ∈ T, (B P).card)*3^(2*l) :=
      Nat.mul_le_mul card_biUnion_le (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ S.card*3^l := by
      rw [sum_mul]
      refine (sum_le_sum ht).trans ?_
      rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ hT

theorem bandExceptions_card (hS : Box S N) (M a : R3) (L : ℕ)
    (hd : p.natDegree+3*U ≤ N) :
    (bandExceptions S L U M a p).card * 3^L ≤ (U+1)*S.card := by
  let I := (range (U+1)).filter (L ≤ ·)
  have hsub : bandExceptions S L U M a p ⊆ I.biUnion (bandAt S M a p) := by
    intro x hx
    obtain ⟨hs,hz,h⟩ := mem_filter.mp hx
    unfold SimpleBand at h
    push Not at h
    obtain ⟨P,hP,h₀,h₁,h₂⟩ := h
    obtain ⟨hm,hi,_,ha⟩ := (pelletAvoid_iff hz).mp hP
    exact mem_biUnion.mpr ⟨P.natDegree,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₁),h₀⟩,
      mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨(countMonicBox_mem _ _).mpr ⟨hm,rfl⟩,hi,ha⟩,
        mem_filter.mpr ⟨hs,h₂⟩⟩⟩
  have hI : I.card ≤ U+1 := (card_filter_le _ _).trans_eq (card_range _)
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have h (l : ℕ) (hl : l ∈ I) : (bandAt S M a p l).card * 3^L ≤ S.card := by
    obtain ⟨hj,hL⟩ := mem_filter.mp hl
    have := mem_range.mp hj
    exact bandAt_card hS M a hL (by omega)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hI

end
end Chowla05

/- PairTail05 -/
/- On the first row remove also the simple primes lying in the repeated
part of the second row. The new quotient is then coprime to both repeated
parts. We do not require coprimality of the two original inputs. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {a b i j F G f g : R3}

def extras (a b : R3) := (monicDivisors05 b).filter (fun i => Squarefree i ∧ IsCoprime a i)

theorem mem_extras (hb : b.Monic) :
    i ∈ extras a b ↔ i.Monic ∧ i ∣ b ∧ Squarefree i ∧ IsCoprime a i := by
  rw [extras,mem_filter,mem_monicDivisors05 hb.ne_zero,and_assoc]

def live (a b i f : R3) := a*i ∣ f ∧ IsCoprime (a*b) (f /ₘ (a*i))

theorem extra_exists (hb : b.Monic) (h : Tail05 f a F) :
    ∃ i ∈ extras a b, live a b i f ∧ Squarefree (f /ₘ (a*i)) := by
  let i := normalize (EuclideanDomain.gcd F b)
  have hiF : i ∣ F := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hib : i ∣ b := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hi : i.Monic := monic_normalize
    (ne_zero_of_dvd_ne_zero h.hF.ne_zero (EuclideanDomain.gcd_dvd_left F b))
  obtain ⟨X,hX⟩ := hiF
  have hs : Squarefree (i*X) := hX ▸ h.sq
  have hc : IsCoprime a (i*X) := hX ▸ h.cop
  have hx : IsCoprime i X := (IsRelPrime.of_squarefree_mul hs).isCoprime
  have hc' : IsCoprime b X := by
    refine isCoprime_of_irreducible_dvd (fun h => hb.ne_zero h.1) ?_
    intro P hp hd hd'
    have hdF : P ∣ F := by rw [hX]; exact hd'.mul_left _
    have hdi : P ∣ i := dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hdF hd)
    exact hp.not_isUnit (hx.isUnit_of_dvd' hdi hd')
  refine ⟨i,(mem_extras hb).mpr ⟨hi,hib,hs.of_mul_left,hc.of_mul_right_left⟩,?_⟩
  rw [live,h.eq,hX,← mul_assoc,mul_divByMonic_cancel_left _ (h.ha.mul hi)]
  exact ⟨⟨dvd_mul_right _ _,hc.of_mul_right_right.mul_left hc'⟩,hs.of_mul_right⟩

theorem extra_tail (hf : f.Monic) (ha : a.Monic) (hb : b.Monic) (hp : Powerful05 a)
    (hi : i ∈ extras a b) (hl : live a b i f) (hs : Squarefree (f /ₘ (a*i))) :
    Tail05 f a (f /ₘ a) := by
  obtain ⟨him,hib,his,hic⟩ := (mem_extras hb).mp hi
  obtain ⟨⟨X,rfl⟩,hc⟩ := hl
  rw [mul_divByMonic_cancel_left _ (ha.mul him)] at hs hc
  have hxi := hc.of_mul_left_right.of_isCoprime_of_dvd_left hib
  rw [mul_assoc,mul_divByMonic_cancel_left _ ha]
  rw [mul_assoc] at hf
  exact ⟨ha,ha.of_mul_monic_left hf,rfl,hp,squarefree_mul_iff.mpr
    ⟨hxi.isRelPrime,his,hs⟩,hic.mul_right hc.of_mul_left_left⟩

theorem extra_divides (ha : a.Monic) (hb : b.Monic)
    (hi : i ∈ extras a b) (hj : j ∈ extras a b)
    (hl : live a b i f) (hl' : live a b j f) : i ∣ j := by
  obtain ⟨him,hib,_⟩ := (mem_extras hb).mp hi
  obtain ⟨hjm,_⟩ := (mem_extras hb).mp hj
  obtain ⟨⟨X,rfl⟩,hc⟩ := hl'
  rw [mul_divByMonic_cancel_left _ (ha.mul hjm)] at hc
  have hd : a*i ∣ a*(j*X) := by rw [← mul_assoc]; exact hl.1
  exact (hc.of_mul_left_right.of_isCoprime_of_dvd_left hib).dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left ha.ne_zero).mp hd)

theorem extra_unique (ha : a.Monic) (hb : b.Monic)
    (hi : i ∈ extras a b) (hj : j ∈ extras a b)
    (hl : live a b i f) (hl' : live a b j f) : i = j := by
  have him := ((mem_extras hb).mp hi).1
  have hjm := ((mem_extras hb).mp hj).1
  exact eq_of_dvd_of_natDegree_le_of_leadingCoeff (extra_divides ha hb hi hj hl hl')
    (natDegree_le_of_dvd (extra_divides ha hb hj hi hl' hl) him.ne_zero)
    (him.leadingCoeff.trans hjm.leadingCoeff.symm)

theorem extra_point (hf : f.Monic) (ha : a.Monic) (hb : b.Monic) (hp : Powerful05 a)
    (z : ℂ) :
    (∑ i ∈ extras a b, if live a b i f ∧ Squarefree (f /ₘ (a*i)) then z else 0) =
      if tailHit a f then z else 0 := by
  by_cases hh : tailHit a f
  · obtain ⟨i,hi,hl,hs⟩ := extra_exists hb (hh.decomp ha hp hf)
    rw [ite_eq_left hh,sum_eq_single_of_mem i hi,ite_eq_left (And.intro hl hs)]
    exact fun j hj hne => ite_eq_right (fun h => hne (extra_unique ha hb hj hi h.1 hl))
  · rw [ite_eq_right hh]
    exact sum_eq_zero fun i hi => ite_eq_right fun h => hh (extra_tail hf ha hb hp hi h.1 h.2).hit

end
end Chowla05

/- PairShift05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {a b i j f g U H : R3}

def LocalHit (U H f : R3) := H ∣ f ∧ IsCoprime U (f /ₘ H)

def step (A U H : R3) := A*(U /ₘ H)*U^2

theorem step_eq (A : R3) (hm : H.Monic) (hh : H ∣ U) :
    H*step A U H = A*U^3 := by
  obtain ⟨t,rfl⟩ := hh
  rw [step,mul_divByMonic_cancel_left _ hm]
  ring

theorem step_dvd (A : R3) (hm : H.Monic) (hh : H ∣ U) : step A U H ∣ A*U^3 :=
  (step_eq A hm hh) ▸ dvd_mul_left _ _

theorem step_change (A y : R3) (hm : H.Monic) (hh : H ∣ U) (hf : H ∣ f) :
    f+A*(U*y)^3 = H*(f /ₘ H+step A U H*y^3) := by
  obtain ⟨g,rfl⟩ := hf
  rw [mul_divByMonic_cancel_left _ hm,mul_add,← mul_assoc H,step_eq A hm hh,mul_pow,mul_assoc A]

theorem step_quot (A y : R3) (hm : H.Monic) (hh : H ∣ U) (hf : H ∣ f) :
    (f+A*(U*y)^3) /ₘ H = f /ₘ H+step A U H*y^3 := by
  rw [step_change A y hm hh hf,mul_divByMonic_cancel_left _ hm]

theorem step_live (A y : R3) (hm : H.Monic) (hh : H ∣ U) :
    LocalHit U H (f+A*(U*y)^3) ↔ LocalHit U H f := by
  have hs : H ∣ A*(U*y)^3 := by
    rw [mul_pow,← mul_assoc,← step_eq A hm hh]
    exact (dvd_mul_right _ _).mul_right _
  rw [LocalHit, LocalHit, dvd_add_left hs]
  by_cases hd : H ∣ f
  · rw [step_quot A y hm hh hd]
    have hdv : U ∣ step A U H*y^3 :=
      ((dvd_pow_self U (by decide : (2:ℕ) ≠ 0)).mul_left _).mul_right _
    obtain ⟨z,hz⟩ := hdv
    rw [hz]
    exact and_congr_right fun _ => ⟨fun h => h.of_add_mul_left_right,fun h => h.add_mul_left_right z⟩
  · simp only [hd,false_and]

theorem step_coprime {A : R3} (hm : H.Monic) (hh : H ∣ U) (hf : LocalHit U H f)
    (hc : IsCoprime f A) : IsCoprime (f /ₘ H) (step A U H) := by
  have hd : f /ₘ H ∣ f := by
    obtain ⟨g,hg⟩ := hf.1
    rw [hg,mul_divByMonic_cancel_left _ hm]
    exact dvd_mul_left _ _
  exact ((hc.of_isCoprime_of_dvd_left hd).mul_right (hf.2.symm.pow_right (n := 3)))
    |>.of_isCoprime_of_dvd_right (step_dvd A hm hh)

theorem step_W (A : R3) (hm : H.Monic) (hh : H ∣ U) (hf : H ∣ f) :
    H^2*W (step A U H) (f /ₘ H) = U^3 * W A f := by
  rw [← W_mul_both,step_eq A hm hh]
  obtain ⟨g,rfl⟩ := hf
  rw [mul_divByMonic_cancel_left _ hm]
  have hu : derivative (U ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
  simp only [W,hasseDeriv_one,derivative_mul,hu]
  ring

theorem step_W_ne {A : R3} (hu : U.Monic) (hm : H.Monic) (hh : H ∣ U)
    (hf : H ∣ f) (hz : W A f ≠ 0) : W (step A U H) (f /ₘ H) ≠ 0 := by
  intro h
  have ht := step_W A hm hh hf
  rw [h,mul_zero] at ht
  exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hz ht.symm

theorem extra_product (ha : a.Monic) (hb : b.Monic) (hi : i ∈ extras a b) :
    (a*i).Monic ∧ a*i ∣ a*b :=
  ⟨ha.mul ((mem_extras hb).mp hi).1, mul_dvd_mul_left a ((mem_extras hb).mp hi).2.1⟩






variable {P A : R3}

theorem step_dvd_iff (hm : H.Monic) (hh : H ∣ U) (hf : H ∣ f)
    (hi : Irreducible P) (hpu : ¬P ∣ U) (j : ℕ) :
    P^j ∣ W (step A U H) (f /ₘ H) ↔ P^j ∣ W A f := by
  have hc := hi.coprime_iff_not_dvd.mpr hpu
  have hc₁ : IsCoprime (P^j) (H^2) :=
    (hc.of_isCoprime_of_dvd_right hh).pow_left.pow_right
  have hc₂ : IsCoprime (P^j) (U^3) := hc.pow_left.pow_right
  rw [← hc₁.dvd_mul_left_iff,step_W A hm hh hf,hc₂.dvd_mul_left_iff]

theorem step_active_iff (hu : U.Monic) (hm : H.Monic) (hh : H ∣ U) (hf : H ∣ f)
    (hz : W A f ≠ 0) (hd : U.natDegree < P.natDegree) :
    P ∈ FqtPellet.avoid (W (step A U H) (f /ₘ H)) (step A U H) ↔
      P ∈ FqtPellet.avoid (W A f) A := by
  have hpu : ¬ P ∣ U := fun h => hd.not_ge (natDegree_le_of_dvd h hu.ne_zero)
  rw [pelletAvoid_iff (step_W_ne hu hm hh hf hz),pelletAvoid_iff hz]
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  have hdvd := step_dvd_iff (A := A) hm hh hf hi hpu 1
  rw [pow_one] at hdvd
  rw [hdvd]
  refine and_congr_right fun _ => not_congr ⟨?_,?_⟩
  · intro h
    exact (hi.prime.dvd_or_dvd (h.trans (step_dvd A hm hh))).resolve_right
      (fun h' => hpu (hi.prime.dvd_of_dvd_pow h'))
  · exact fun h => (h.mul_right _).mul_right _

theorem step_simple (hu : U.Monic) (hm : H.Monic) (hh : H ∣ U) (hf : H ∣ f)
    (hz : W A f ≠ 0) (hd : U.natDegree < P.natDegree)
    (ha : P ∈ FqtPellet.avoid (W A f) A) (hs : ¬ P^2 ∣ W A f) :
    FqtPellet.ord P (W (step A U H) (f /ₘ H)) = 1 := by
  have he := step_W_ne hu hm hh hf hz
  obtain ⟨hpm,hi,hdiv,_⟩ := (pelletAvoid_iff he).mp
    ((step_active_iff hu hm hh hf hz hd).mpr ha)
  have hpu : ¬ P ∣ U := fun h => hd.not_ge (natDegree_le_of_dvd h hu.ne_zero)
  exact witness_ord_one he hpm hi hdiv (fun h => hs ((step_dvd_iff hm hh hf hi hpu 2).mp h))

end
end Chowla05

/- SingleDef -/
namespace Chowla05.Single
open Chowla02 Polynomial Finset

def cost (n r : ℕ) := (poolPrice n)^(100*n/r+20)

structure Params (n x N r m t u : ℕ) : Prop where
  total : N + x = n
  length : 100*r ≤ N
  shift : N ≤ 3*m+r
  round : 3*m+r ≤ N+2
  short : t = 2*m-50*r
  pos : 1 ≤ u
  small : 10000*u ≤ r
  price : cost n r ≤ 3^u
  div : Sparse.DivCap (12*n) (3^u)

def Witness (r t : ℕ) (D F : R3) : Prop :=
  ∃ Z : Finset R3, (∑ P ∈ Z, P.natDegree) = t ∧
    ∀ P ∈ Z, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r ∧
      ¬P ∣ D ∧ P ∣ F

structure Control (n r t u : ℕ) (D a : R3) (S : Finset R3) (ρ : R3 → R3 → ℂ) : Prop where
  amp : ∀ V ∈ S, ∀ p ∈ primePool3 r,
    ‖ρ p (W (D*p) (D*V+a))‖ * 3^r ≤ (cost n r : ℝ)
  support : ∀ V ∈ S, ∀ p ∈ primePool3 r, ρ p (W (D*p) (D*V+a)) ≠ 0 →
    ¬p ∣ D*a ∧ (¬p ∣ W (D*p) (D*V+a)) ∧ W (D*p) (D*V+a) ≠ 0 ∧
      Witness r t D (W (D*p) (D*V+a))
  error : ∑ V ∈ S, ‖1 - ∑ p ∈ primePool3 r, ρ p (W (D*p) (D*V+a))‖^2 ≤
      (S.card:ℝ) * (((3:ℝ)^u)⁻¹)^2

def ShortCover : Prop :=
  ∀ {n x N r m t u : ℕ}, Params n x N r m t u → ∀ {D a : R3} {S : Finset R3},
    D.Monic → D.natDegree = x → a ≠ 0 → a.natDegree ≤ n → Box S N →
    ∃ ρ, Control n r t u D a S ρ

end Chowla05.Single

/- PairWitness05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {P A B F G U H I : R3} {L R r t : ℕ} {S T : Finset R3}

structure ActiveSet (L R : ℕ) (A F : R3) (S : Finset R3) : Prop where
  nz : W A F ≠ 0
  act : ∀ P ∈ S, P ∈ FqtPellet.avoid (W A F) A
  lo : ∀ P ∈ S, L ≤ P.natDegree
  hi : ∀ P ∈ S, P.natDegree ≤ R
  once : ∀ P ∈ S, ¬ P^2 ∣ W A F

def Separate (L : ℕ) (A F B G : R3) : Prop :=
  ∀ P ∈ FqtPellet.avoid (W A F) A, P ∈ FqtPellet.avoid (W B G) B → P.natDegree < L

theorem single_active {D p : R3}
    (hi : Irreducible p) (hp : p.natDegree = r) (hr : 0 < r)
    (hw : Single.Witness r t D (W (D*p) F))
    (hz : W (D*p) F ≠ 0) (hs : SimpleBand (r/10) (r/2) (D*p) F) :
    ∃ S, (∑ P ∈ S, P.natDegree) = t ∧ ActiveSet (r/10) (r/2) (D*p) F S := by
  obtain ⟨S,h₀,h⟩ := hw
  have hlo (P : R3) (hP : P ∈ S) : r/10 ≤ P.natDegree := by
    have := (h P hP).2.2.1
    omega
  have hhi (P : R3) (hP : P ∈ S) : P.natDegree ≤ r/2 := by
    have := (h P hP).2.2.2.1
    omega
  have ha (P : R3) (hP : P ∈ S) : P ∈ FqtPellet.avoid (W (D*p) F) (D*p) := by
    obtain ⟨hm,hq,_,hd,hD,hW⟩ := h P hP
    refine (pelletAvoid_iff hz).mpr ⟨hm,hq,hW,fun hdiv => ?_⟩
    have hpp := (hq.prime.dvd_or_dvd hdiv).resolve_left hD
    have := natDegree_le_of_dvd (hq.associated_of_dvd hi hpp).symm.dvd hm.ne_zero
    omega
  exact ⟨S,h₀,hz,ha,hlo,hhi,fun P hP => hs P (ha P hP) (hlo P hP) (hhi P hP)⟩

theorem Separate.symm (h : Separate L A F B G) : Separate L B G A F :=
  fun P h₁ h₂ => h P h₂ h₁

theorem Separate.disjoint (h : Separate L A F B G)
    (ha : ActiveSet L R A F S) (hb : ActiveSet L R B G T) : Disjoint S T :=
  disjoint_left.mpr fun P hP hQ => (h P (ha.act P hP) (hb.act P hQ)).not_ge (ha.lo P hP)


theorem Separate.shift (h : Separate L A F B G) (hz : W A F ≠ 0) (hz' : W B G ≠ 0)
    (hu : U.Monic) (hd : U.natDegree < L) (hm : H.Monic) (hi : I.Monic)
    (hh : H ∣ U) (hh' : I ∣ U) (hf : H ∣ F) (hg : I ∣ G) :
    Separate L (step A U H) (F /ₘ H) (step B U I) (G /ₘ I) := by
  intro P h₁ h₂
  by_contra! hP
  exact (h P ((step_active_iff hu hm hh hf hz (hd.trans_le hP)).mp h₁)
    ((step_active_iff hu hi hh' hg hz' (hd.trans_le hP)).mp h₂)).not_ge hP

theorem pair_active (ha : ActiveSet L R A F S) (hb : ActiveSet L R B G T)
    (h : Separate L A F B G) (hu : U.Monic) (hd : U.natDegree < L)
    (hm : H.Monic) (hi : I.Monic) (hh : H ∣ U) (hh' : I ∣ U) (hf : H ∣ F) (hg : I ∣ G) :
    ∀ P ∈ S ∪ T, pelletOne (W (step A U H) (F /ₘ H)) (step A U H)
      (W (step B U I) (G /ₘ I)) (step B U I) P Odd := by
  intro P hP
  have hsep := h.shift ha.nz hb.nz hu hd hm hi hh hh' hf hg
  rcases mem_union.mp hP with hp|hp
  · have hL := ha.lo P hp
    have hD := hd.trans_le hL
    have hA := (step_active_iff hu hm hh hf ha.nz hD).mpr (ha.act P hp)
    refine Or.inl ⟨hA,fun hB => (hsep P hA hB).not_ge hL,?_⟩
    rw [step_simple hu hm hh hf ha.nz hD (ha.act P hp) (ha.once P hp)]
    exact odd_one
  · have hL := hb.lo P hp
    have hD := hd.trans_le hL
    have hB := (step_active_iff hu hi hh' hg hb.nz hD).mpr (hb.act P hp)
    refine Or.inr ⟨hB,fun hA => (hsep P hA hB).not_ge hL,?_⟩
    rw [step_simple hu hi hh' hg hb.nz hD (hb.act P hp) (hb.once P hp)]
    exact odd_one

end
end Chowla05

/- SparseWide -/
namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d t K N L W₀ r j : ℕ} {A F B G R : R3} {T : Finset (R3 × R3)} {P : Finset (R3 × R3)}

theorem large_budget_wide (hn : n ≤ m) (hd : d ≤ n) (hl : 2*d+W₀ ≤ L) (hu : L+W₀ ≤ 2*level m n d) :
    (3^n * (K^2 * 3^(m-d)) + 3^n*3^(m+n-L)*(K^2*(3^(n-d)+3^(m-d)*K))) *
      3^((L+1)/2+W₀/4) ≤ cost K * 3^(2*level m n d) := by
  have h₁ : 3^(n-d) ≤ (3:ℕ)^(m-d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (3^n * (K^2 * 3^(m-d)) + 3^n*3^(m+n-L)*(K^2*(3^(m-d)+3^(m-d)*K))) *
      3^((L+1)/2+W₀/4) := by gcongr
    _ ≤ (3^n * (K^2 * 3^(m-d))*3^(m+n-L) + 3^n*3^(m+n-L)*(K^2*(3^(m-d)+3^(m-d)*K))) *
      3^((L+1)/2+W₀/4) := by
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add_right
      exact Nat.le_mul_of_pos_right _ (by positivity)
    _ = K^2*(2+K)*3^(level m n d+(m+n-L)+((L+1)/2+W₀/4)) := by
      unfold level
      simp only [pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (by decide) (by unfold level at *; omega))

theorem collisions_wide (hT : Supported A F B G d m n T)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+n) ≤ N) (hf : F.natDegree+3*n ≤ N)
    (hb : B.natDegree+3*(m+n) ≤ N) (hg : G.natDegree+3*n ≤ N)
    (hK : DivCap N K) (hR : R ≠ 0)
    (hn : n ≤ m) (hd : d ≤ n)
    (hl : 2*d+W₀ ≤ R.natDegree) (hu : R.natDegree+W₀ ≤ 2*level m n d) (c : R3) :
    (shortCollisions R c T).card * 3^((R.natDegree+1)/2+W₀/4) ≤
      cost K * 3^(2*level m n d) := by
  have ht := hT.card (by omega : n ≤ N) hK
  exact (Nat.mul_le_mul_right _ ((collision_large hT h₁ h₂ ha hf hb hg hK hR c).trans
    (Nat.add_le_add_right ht _))).trans (large_budget_wide hn hd hl hu)

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {t : ℕ} [Fintype (V3 t)] (S : Finset R3)
  [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

/-- Apply the Task02 shifted complete moment to a sparse set of multiplier
    pairs. n is the multiplier box length and d is the sum of moving degrees. -/
theorem inner_bound_wide (hT : Supported A F B G d m n T)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+n) ≤ N) (hf : F.natDegree+3*n ≤ N)
    (hb : B.natDegree+3*(m+n) ≤ N) (hg : G.natDegree+3*n ≤ N)
    (hK : DivCap N K) (hu' : ∀ z ∈ T, ∀ P ∈ S, ¬P ∣ z.2)
    (hn : n ≤ m) (hd : d ≤ n)
    (hl : 2*d+W₀ ≤ (∏ P ∈ S,P).natDegree)
    (hu : (∏ P ∈ S,P).natDegree+W₀ ≤ 2*level m n d)
    (Q : J → R3) (hQ : ∀ j, (Q j).natDegree+W₀ ≤ t)
    (g : J → R3 → ℂ) (hG : ∀ j x, ‖g j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → g j x = g j y)
    (χ : (R3 × R3) → AddChar (V3 t) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W₀ ≤ t) (hWP : ∀ P ∈ S, W₀ ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hc : (S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card ≤
      3^(W₀/8)) :
    (∑ z ∈ T, diffInner S t c g χ z) * 3^(W₀/(16*r)/2^Fintype.card J) ≤
      (S.card*4^Fintype.card J+1:ℝ) * mass K (level m n d) := by
  let _ := boxFintype W₀
  have hup : (∏ P ∈ S,P).natDegree ≤ 2*r*W₀ := by
    rw [mul_assoc]
    unfold level at hu
    omega
  have hR : (∏ P ∈ S,P) ≠ 0 := prod_ne_zero_iff.mpr fun P hP => (hS P hP).1.ne_zero
  have h := diffPhysical S T Q hQ g hG hp χ c r hr hS hu' hWt hWP hup
  have hE := diffBad_ratio S Q (fun P hP => (hS P hP).2) hq hWP r
  have ht := mass_bound hT (by omega : n ≤ N) hK
  refine diffRoot T (diffInner S t c g χ) (fun _ _ => norm_nonneg _) (by positivity)
    (le_add_of_nonneg_left (by positivity)) ht ?_
  refine normalize_sparse (by positivity) ht (by positivity) (by positivity)
    (by positivity) hr ?_ hc hE h
  exact_mod_cast collisions_wide hT h₁ h₂ ha hf hb hg hK hR hn hd hl hu c


end Chowla05.Sparse

namespace Chowla05.Sparse
open Chowla02 Finset Polynomial
open scoped Classical
variable {m n d t K N L W₀ r j : ℕ} {A F B G R : R3} {P : Finset (R3 × R3)}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  (S : Finset R3) [∀ p : S, Fact (Irreducible p.val)]
  [∀ p : S, Fintype (AdjoinRoot p.val)] [∀ p : S, DecidableEq (AdjoinRoot p.val)]
  [Fintype (V3 m)]

theorem shift_bound_wide (hP : Family A B d P)
    (hcop : ∀ z ∈ P, IsCoprime (z.1*z.2) (∏ p ∈ S,p))
    (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree+3*(m+(m-t)) ≤ N) (hf : F.natDegree+3*(m-t) ≤ N)
    (hb : B.natDegree+3*(m+(m-t)) ≤ N) (hg : G.natDegree+3*(m-t) ≤ N)
    (hK : DivCap N K)
    (hd : d+W₀ ≤ m-t)
    (hl : 2*d+W₀ ≤ (∏ p ∈ S,p).natDegree)
    (hu : (∏ p ∈ S,p).natDegree+W₀ ≤ 2*level m (m-t) d)
    (Q : J → R3) (hQ : ∀ j, (Q j).natDegree+W₀ ≤ t)
    (g : J → R3 → ℂ) (hG : ∀ j x, ‖g j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → g j x = g j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (hne : S.Nonempty)
    (hq : ∀ p ∈ S, ∀ j, IsCoprime p (Q j))
    (hWt : W₀ ≤ t) (hWP : ∀ p ∈ S, W₀ ≤ p.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hsize : 2*S.card ≤ 3^W₀)
    (hc : (S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card ≤
      3^(W₀/8)) :
    ‖∑ w : V3 m, weight A F B G P L w.val * diffWeighted S c g χ w‖ *
        3^(W₀/(16*r)/2^Fintype.card J) ≤
      2*(K:ℝ)^2*(S.card*4^Fintype.card J+1)*(K+1)^2*3^m := by
  let _ := boxFintype t
  have hS' (p) (h : p ∈ S) := (hS p h).2
  have hv := translated (A := A) (F := F) (B := B) (G := G) (t := t) hP hS' hne
    hcop (by omega : m-t ≤ N) hK L hL g χ c
  have hy := inner_bound_wide S (hP.support (m := m) (n := m-t) (F := F) (G := G) hne)
    h₁ h₂ ha hf hb hg hK (Family.primes hcop hS') (by omega) (by omega) hl hu
    Q hQ g hG hp (diffTwist t χ) c hS hq hWt hWP hr hm hc
  refine outer_cost (by omega : d ≤ m-t) (by omega) (norm_nonneg _) (by positivity) ?_ hv hy
  exact_mod_cast good_size (fun p hp' => ⟨(hS p hp').1.ne_zero,hWP p hp'⟩)
    (by omega : W₀ ≤ m-t-d) hsize

/-- Shifted short sum with moving divisors and arbitrary bounded joint weights.
    The estimate holds on every nondegenerate fiber, including small degrees. -/
theorem fixed_bound_wide (hP : Family A B d P)
    (hcop : ∀ z ∈ P, IsCoprime (z.1*z.2) (∏ p ∈ S,p))
    (L : R3 × R3 → ℂ) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (h₁ : W A F ≠ 0) (h₂ : W B G ≠ 0)
    (ha : A.natDegree ≤ 6*m) (hf : F.natDegree ≤ 6*m)
    (hb : B.natDegree ≤ 6*m) (hg : G.natDegree ≤ 6*m)
    (hd : d+W₀ ≤ m-t)
    (hl : 2*d+W₀ ≤ (∏ p ∈ S,p).natDegree)
    (hu : (∏ p ∈ S,p).natDegree+2*t+2*d+W₀ ≤ 4*m)
    (hj : Fintype.card J ≤ j) (Q : J → R3) (hQ : ∀ j, (Q j).natDegree+W₀ ≤ t)
    (g : J → R3 → ℂ) (hG : ∀ j x, ‖g j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → g j x = g j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (hne : S.Nonempty)
    (hq : ∀ p ∈ S, ∀ j, IsCoprime p (Q j))
    (hWt : W₀ ≤ t) (hWP : ∀ p ∈ S, W₀ ≤ p.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀) :
    ‖∑ w : V3 m, weight A F B G P L w.val * diffWeighted S c g χ w‖ *
      3^(m/fixedDen r j) ≤ fixedConstant r j * 3^m := by
  rcases le_or_gt m (fixedLimit r j) with h|h
  · exact fixed_small hP L hL _ (diffWeighted_unit S c g χ hG) (by omega) h
  obtain ⟨hK,hcost,hrw,hpos⟩ := fixed_ready hr hm h
  have hsize : S.card ≤ 2*r := by
    apply (Nat.mul_le_mul_right_iff hpos).mp
    calc
      _ = ∑ _p ∈ S, W₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ S, p.natDegree := sum_le_sum fun p hP' => hWP p hP'
      _ = (∏ p ∈ S,p).natDegree :=
        (natDegree_prod S (fun p => p) (fun p hP' => (hS p hP').1.ne_zero)).symm
      _ ≤ 2*(r*W₀) := by omega
      _ = 2*r*W₀ := by ring
  refine fixed_large_cost (norm_nonneg _) hr hm hj hsize ?_
  have h₃ := shift_bound_wide S hP hcop L hL h₁ h₂ (by omega) (by omega) (by omega) (by omega)
    hK hd hl (by unfold level; omega) Q hQ g hG hp χ c hS hne hq hWt hWP hr hm
    (by omega) ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans (diffLimit_cost hr hj hsize hcost))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h₃

end Chowla05.Sparse

/- WideMoving05 -/
/- Adapted from Grouped05 and Task02 WitnessGrouped. The divisor labels stay in the
   sum through the common ratio count. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {m W U k r q : ℕ} {D : Finset (R3 × R3)} {A X B Y : R3}
  {L : R3 × R3 → ℂ} [Fintype (V3 m)]

theorem wideGrouped {S : Finset R3} (hP : Sparse.Family A B q D) (hL : ∀ z ∈ D, ‖L z‖ ≤ 1)
    (h₁ : Chowla02.W A X ≠ 0) (h₂ : Chowla02.W B Y ≠ 0)
    (ha : A.natDegree ≤ 6*m) (hf : X.natDegree ≤ 6*m)
    (hb₀ : B.natDegree ≤ 6*m) (hg : Y.natDegree ≤ 6*m)
    (hdq : q+4*U ≤ m) (hs : 2*q+W ≤ (∏ P ∈ S,P).natDegree)
    (hU : 0 < U) (hWU : W ≤ U) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (a : R3 → R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (_hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+2*q+W ≤ 4*m) :
    ‖∑ w : V3 m, Sparse.weight A X B Y (away D S) L w.val * (χ w * ((∏ P ∈ T, F P w.val) *
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ))))‖ * 3^(m/Sparse.fixedDen r (k+1)) ≤
      Sparse.fixedConstant r (k+1) * 3^m := by
  let _ : ∀ P : S, Fact (Irreducible P.val) := fun P => ⟨(hS P.val P.property).2⟩
  let _ : ∀ P : S, Fintype (AdjoinRoot P.val) := fun P => by
    have : Module.Finite (ZMod 3) (AdjoinRoot P.val) :=
      (hS P.val P.property).1.finite_adjoinRoot
    have : Finite (AdjoinRoot P.val) := Module.finite_of_finite (ZMod 3)
    exact Fintype.ofFinite _
  let _ : ∀ P : S, DecidableEq (AdjoinRoot P.val) := fun P => Classical.decEq _
  obtain ⟨c,hc⟩ := pelletCRT S hS a
  simp_rw [hc]
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hU S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hh : ∀ X : C, (∏ P ∈ X.val,P).natDegree + W ≤ 3*U :=
    fun X => (Nat.add_le_add_left hWU _).trans (hdeg X)

  have haway : ∀ z ∈ away D S, IsCoprime (z.1*z.2) (∏ p ∈ S,p) := by
    intro z hz
    exact (IsCoprime.prod_left fun p h => (hS p h).2.coprime_iff_not_dvd.mpr
      ((mem_filter.mp hz).2 p h)).symm
  have h := Sparse.fixed_bound_wide S (away_family hP S) haway L (fun z hz => hL z (mem_filter.mp hz).1)
    h₁ h₂ ha hf hb₀ hg (t := 3*U) (by omega) hs (by omega) hj
    (fun V : C => ∏ p ∈ V.val, p) hh (fun V : C => fun x => ∏ p ∈ V.val, F p x)
    hb' hp' χ c hS hne hcop' (by omega) hWP hr hm
  simpa only [diffWeighted,hprod] using h

end Chowla05



/- Adapted from MovingPellet05 and Task02 PelletShort. Both moving-divisor sums are retained. -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
variable {D A B C X Y : R3} {S T E : Finset R3} {m W U k r N K q : ℕ}
  {Pairs : Finset (R3 × R3)} {L : R3 × R3 → ℂ} [Fintype (V3 m)]

theorem wideMovingPellet
    (hP : Sparse.Family A C q Pairs) (hL : ∀ z ∈ Pairs, ‖L z‖ ≤ 1)
    (h₁ : Chowla02.W A X ≠ 0) (h₂ : Chowla02.W C Y ≠ 0)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (ha : A.natDegree ≤ 6*m) (hX : X.natDegree ≤ 6*m)
    (hb₀ : C.natDegree ≤ 6*m) (hY : Y.natDegree ≤ 6*m)
    (hK : Sparse.DivCap N K) (hn : 9*m ≤ N)
    (hdq : q+4*U ≤ m) (hq : 2*q+W ≤ (∏ P ∈ S,P).natDegree) (hW : 0 < W)
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (hne : S.Nonempty) (hsw : ∀ P ∈ S, W ≤ P.natDegree)
    (htU : ∀ P ∈ T, P.natDegree ≤ U) (heU : ∀ P ∈ E, U < P.natDegree)
    (hU : 0 < U) (hWU : W ≤ U) (hk : D.natDegree+B.natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hl : (∏ P ∈ S,P).natDegree + 6*U + 2*q + W ≤ 4*m)
    (a b : R3 → R3) (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, Sparse.weight A X C Y Pairs L w.val * (χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val))‖ *
      3^(m/Sparse.fixedDen r (k+1)) ≤
        (Sparse.fixedConstant r (k+1)+(2*k+8*r)*(K:ℝ)^2) * 3^m := by
  obtain ⟨hS,hT,hE,ht,he'⟩ := pelletSupplies hd hb hu
  have hc : E.card ≤ k := by
    apply (Nat.mul_le_mul_right_iff hU).mp
    calc
      _ = ∑ _P ∈ E, U := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := (sum_le_sum (fun P hP => (heU P hP).le)).trans (he'.trans hk)
  have hcop (P : R3) (hp : P ∈ S) (Q : R3) (hq : Q ∈ T) : IsCoprime P Q := by
    refine (hS P hp).2.coprime_iff_not_dvd.mpr fun h => ?_
    have heq := eq_of_monic_of_associated (hS P hp).1 (hT Q hq).1
      ((hS P hp).2.associated_of_dvd (hT Q hq).2 h)
    exact disjoint_left.mp hst hp (heq.symm ▸ hq)
  obtain ⟨c,hc'⟩ := pelletSplit hd hb hst he hu hs hev a b
  let F (P x : R3) := pelletTerm D A a P x * pelletTerm B C b P x
  have hF (P x : R3) : ‖F P x‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletTerm_unit A a P x hd)).trans
      (pelletTerm_unit C b P x hb)
  have hp (P : R3) (_ : P ∈ T) (x y : R3) (h : P ∣ x-y) : F P x = F P y :=
    congrArg₂ (· * ·) (pelletTerm_periodic A a hd h) (pelletTerm_periodic C b hb h)
  let f (w : V3 m) := χ w * (pelletProduct D A a w.val * pelletProduct B C b w.val)
  let g (w : V3 m) := χ w * ((∏ P ∈ T, F P w.val) *
    (∏ P ∈ S, (FqtPellet.eta P (w.val+c P) : ℂ)))
  have hf (w : V3 m) : ‖f w‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pelletProduct_norm hd a _)).trans
      (pelletProduct_norm hb b _)
  have hg (w : V3 m) : ‖g w‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod, norm_prod]
    refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => hF P _)).trans ?_
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => ?_
    have hq : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; exact ⟨1,rfl⟩
    rw [← FqtPellet.eta_res hq (hS P hP).1 (hS P hP).2, Complex.norm_intCast]
    exact quad_abs_le_one _

  have hshort := wideGrouped hP hL h₁ h₂ ha hX hb₀ hY hdq hq hU hWU T htU (ht.trans hk)
    hcop F (fun P _ => hF P) hp χ c hS hne hsw hr hm hw hl
  have hcard := rough_card hW hm hS hsw (by omega)
  have hstep : m/Sparse.fixedDen r (k+1) ≤ W := by
    have hp : 0 < 2^(k+1) := by positivity
    have hden : 4*r*r ≤ Sparse.fixedDen r (k+1) := by
      unfold Sparse.fixedDen
      exact le_trans (Nat.mul_le_mul_right _ (by omega : 4*r ≤ 16*r))
        (Nat.le_mul_of_pos_right _ hp)
    exact (Nat.div_le_div_left hden (by positivity)).trans
      ((diffFixedExponent hr hm).1.trans (Nat.div_le_self _ _))
  exact moving_errors hstep (by omega) (fun Q h => ⟨(hS Q h).2,hsw Q h⟩)
    hc (fun Q h => ⟨hE Q h,hWU.trans (heU Q h).le⟩) hcard hK hA hC h₁ h₂ (by omega)
    (by omega) (by omega) (by omega) hL c f g hf hg
    (fun w h => congrArg (χ w * ·) (hc' w.val h)) hshort

end Chowla05

/- WidePartition05 -/
/- Adapted from Task02 PelletPartition. Enough small odd primes can be
   taken from *both* witnesses to make up the whole rough modulus deficit. -/
namespace Chowla05

open Chowla02 Polynomial Finset
open scoped Classical

variable {D A B C : R3} {Z : Finset R3} {m W U q : ℕ}

/-- Stop adding distinct witness primes as soon as the requested total is reached. -/
theorem wideSelect {s L : ℕ} (hhi : ∀ P ∈ Z, P.natDegree ≤ U)
    (hL : L ≤ s + ∑ P ∈ Z, P.natDegree) :
    ∃ J : Finset R3, J ⊆ Z ∧ L ≤ s + ∑ P ∈ J, P.natDegree ∧
      s + (∑ P ∈ J, P.natDegree) ≤ max s (L + U) := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hL,by rw [sum_empty,add_zero]; exact le_max_left _ _⟩
  | @insert P Z hp ih =>
    by_cases h : L ≤ s + ∑ Q ∈ Z, Q.natDegree
    · obtain ⟨J,hsub,hlo,hup⟩ := ih (fun Q hQ => hhi Q (mem_insert_of_mem hQ)) h
      exact ⟨J,hsub.trans (subset_insert _ _),hlo,hup⟩
    · refine ⟨insert P Z,Subset.rfl,hL,?_⟩
      rw [sum_insert hp]
      have := hhi P (mem_insert_self _ _)
      omega

/-- Split the Pellet supports into odd rough primes, periodic terms, and
    even rough primes. The rough product satisfies both size conditions in
    'Sparse.fixed_bound_wide'. -/
theorem widePartition (hd : D ≠ 0) (hb : B ≠ 0)
    (hq : q + 4*U ≤ m) (hW : 0 < W) (hWU : W ≤ U)
    (hZ : ∀ P ∈ Z, pelletOne D A B C P Odd)
    (hlo : ∀ P ∈ Z, W ≤ P.natDegree) (hhi : ∀ P ∈ Z, P.natDegree ≤ U)
    (hdis : ∀ P ∈ FqtPellet.avoid D A, P ∈ FqtPellet.avoid B C → P.natDegree ≤ U)
    (hL : 2*q+W ≤ ∑ P ∈ Z,P.natDegree)
    (hH : D.natDegree+B.natDegree+6*U+2*q+W ≤ 4*m+∑ P ∈ Z,P.natDegree) :
    ∃ S T E : Finset R3, Disjoint S T ∧ Disjoint (S ∪ T) E ∧
      (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C ∧
      (∀ P ∈ S, pelletOne D A B C P Odd) ∧
      (∀ P ∈ E, pelletOne D A B C P Even) ∧ S.Nonempty ∧
      (∀ P ∈ S, W ≤ P.natDegree) ∧ (∀ P ∈ T, P.natDegree ≤ U) ∧
      (∀ P ∈ E, U < P.natDegree) ∧ 2*q+W ≤ (∏ P ∈ S,P).natDegree ∧
      (∏ P ∈ S,P).natDegree+6*U+2*q+W ≤ 4*m := by
  let R := FqtPellet.avoid D A ∪ FqtPellet.avoid B C
  let G := R.filter fun P => U < P.natDegree ∧ pelletOne D A B C P Odd
  have hZR : Z ⊆ R := fun P hp => mem_union.mpr ((hZ P hp).imp And.left And.left)
  have hGR : G ⊆ R := filter_subset _ _
  have hGZ : Disjoint G Z :=
    disjoint_left.mpr fun P hg hz => (mem_filter.mp hg).2.1.not_ge (hhi P hz)
  have hcost := witnessUnionDegree hd hb (S := G ∪ Z)
    (fun _ hp => pelletSupport hd hb (union_subset hGR hZR hp))
  rw [sum_union hGZ] at hcost
  obtain ⟨J,hJ,hJl,hJu⟩ := wideSelect (s := ∑ P ∈ G,P.natDegree) hhi
    (hL.trans (Nat.le_add_left _ _))
  let S := G ∪ J
  let T := R.filter fun P => P.natDegree ≤ U ∧ P ∉ J
  let E := R \ (S ∪ T)
  have hSR : S ⊆ R := union_subset hGR (hJ.trans hZR)
  have hsub : S ∪ T ⊆ R := union_subset hSR (filter_subset _ _)
  have hsum : (∑ P ∈ S,P.natDegree) =
      (∑ P ∈ G,P.natDegree) + ∑ P ∈ J,P.natDegree :=
    sum_union (hGZ.mono_right hJ)
  have hne : S.Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hsum
    omega
  have hprod := natDegree_prod S (fun P => P)
    (fun _ hp => (pelletSupport hd hb (hSR hp)).1.ne_zero)
  have hst : Disjoint S T := by
    refine disjoint_left.mpr fun P hs ht => ?_
    obtain ⟨hp,hn⟩ := (mem_filter.mp ht).2
    exact (mem_union.mp hs).elim (fun hg => (mem_filter.mp hg).2.1.not_ge hp) hn
  have hlarge (P : R3) (hp : P ∈ E) : U < P.natDegree := by
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hp
    by_contra! h
    apply hn
    by_cases h₁ : P ∈ J
    · exact mem_union_left _ (mem_union_right _ h₁)
    · exact mem_union_right _ (mem_filter.mpr ⟨hR,h,h₁⟩)
  have heven (P : R3) (hp : P ∈ E) : pelletOne D A B C P Even := by
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hp
    have hl := hlarge P hp
    have hno : ¬ pelletOne D A B C P Odd := fun ho =>
      hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hR,hl,ho⟩)))
    rcases mem_union.mp hR with h | h
    · have h' : P ∉ FqtPellet.avoid B C := fun hb => hl.not_ge (hdis P h hb)
      exact Or.inl ⟨h,h',Nat.not_odd_iff_even.mp fun ho => hno (Or.inl ⟨h,h',ho⟩)⟩
    · have h' : P ∉ FqtPellet.avoid D A := fun hd => hl.not_ge (hdis P hd h)
      exact Or.inr ⟨h,h',Nat.not_odd_iff_even.mp fun ho => hno (Or.inr ⟨h,h',ho⟩)⟩
  refine ⟨S,T,E,hst, disjoint_left.mpr (fun _ h he => (mem_sdiff.mp he).2 h),
    union_sdiff_of_subset hsub, ?_, heven, hne, ?_,
    fun _ hp => (mem_filter.mp hp).2.1, hlarge, ?_, ?_⟩
  · intro P hp
    exact (mem_union.mp hp).elim (fun hg => (mem_filter.mp hg).2.2)
      (fun hj => hZ P (hJ hj))
  · intro P hp
    exact (mem_union.mp hp).elim (fun hg => hWU.trans (mem_filter.mp hg).2.1.le)
      (fun hj => hlo P (hJ hj))
  · rw [hprod,hsum]
    exact hJl
  · rw [hprod,hsum]
    omega

end Chowla05

/- WideShort05 -/
namespace Chowla05

open Chowla02 Polynomial Finset
open scoped Classical

variable {mu : R3 → ℤ} {A X C Y : R3}

/-- The two possible leading coefficients of a nonzero slope give the same
    local Pellet formula, up to a constant of norm at most one. -/
theorem wideRow (hmu : IsMobius3 mu) (hA : IsCoprime X A) (h₁ : W A X ≠ 0) :
    ∃ (z : ℂ) (c : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : R3, (X+A*w^3).Monic →
      (X+A*w^3).natDegree = X.natDegree →
      (mu (X+A*w^3) : ℂ) = z * pelletProduct (W A X) A c w := by
  have h : A ≠ 0 := by
    rintro rfl
    simp [W] at h₁
  have hsign : ∀ u : ZMod 3, u ≠ 0 → u = 1 ∨ u = -1 := by decide
  rcases hsign _ (leadingCoeff_ne_zero.mpr h) with hs | hs
  · exact pelletRow hmu (show A.Monic from hs) hA h₁
  · have hm : (-A).Monic := by rw [Monic,leadingCoeff_neg,hs,neg_neg]
    exact pelletRowNeg hmu hm hA h₁

variable {Z : Finset R3} {m W₀ U k r N K q : ℕ}
  {Pairs : Finset (R3 × R3)} {L : R3 × R3 → ℂ} [Fintype (V3 m)]

/-- Two arbitrary cubic progressions with constant row degrees and moving
    divisor labels. The union of the odd witnesses need only supply the
    lower degree bound and the saving in the upper degree bound. -/
theorem wideShort
    (hmu : IsMobius3 mu)
    (hP : Sparse.Family A C q Pairs) (hL : ∀ z ∈ Pairs, ‖L z‖ ≤ 1)
    (h₁ : W A X ≠ 0) (h₂ : W C Y ≠ 0)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (ha : A.natDegree ≤ 6*m) (hX : X.natDegree ≤ 6*m)
    (hb₀ : C.natDegree ≤ 6*m) (hY : Y.natDegree ≤ 6*m)
    (hK : Sparse.DivCap N K) (hn : 9*m ≤ N)
    (hdq : q+4*U ≤ m) (hW : 0 < W₀) (hWU : W₀ ≤ U)
    (hk : (W A X).natDegree+(W C Y).natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hZ : ∀ P ∈ Z, pelletOne (W A X) A (W C Y) C P Odd)
    (hlo : ∀ P ∈ Z, W₀ ≤ P.natDegree) (hhi : ∀ P ∈ Z, P.natDegree ≤ U)
    (hdis : ∀ P ∈ FqtPellet.avoid (W A X) A, P ∈ FqtPellet.avoid (W C Y) C →
      P.natDegree ≤ U)
    (hl : 2*q+W₀ ≤ ∑ P ∈ Z,P.natDegree)
    (hu : (W A X).natDegree+(W C Y).natDegree+6*U+2*q+W₀ ≤ 4*m+∑ P ∈ Z,P.natDegree)
    (hrow₁ : ∀ w : V3 m, (X+A*w.val^3).Monic ∧ (X+A*w.val^3).natDegree = X.natDegree)
    (hrow₂ : ∀ w : V3 m, (Y+C*w.val^3).Monic ∧ (Y+C*w.val^3).natDegree = Y.natDegree)
    (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, Sparse.weight A X C Y Pairs L w.val *
       (χ w * ((mu (X+A*w.val^3) : ℂ) * (mu (Y+C*w.val^3) : ℂ)))‖ *
        3^(m/Sparse.fixedDen r (k+1)) ≤
      (Sparse.fixedConstant r (k+1)+(2*k+8*r)*(K:ℝ)^2) * 3^m := by
  obtain ⟨S,T,E,hst,he,hU,hs,hev,hne,hsw,htU,heU,hq,hH⟩ :=
    widePartition h₁ h₂ hdq hW hWU hZ hlo hhi hdis hl hu
  obtain ⟨x,a,hx,hx'⟩ := wideRow hmu hA h₁
  obtain ⟨y,b,hy,hy'⟩ := wideRow hmu hC h₂
  have hbound := wideMovingPellet hP hL h₁ h₂ hA hC ha hX hb₀ hY hK hn hdq hq
    hW h₁ h₂ hst he hU hs hev hne hsw htU heU (by omega) hWU hk hr hm (by omega) hH a b χ
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have hrewrite (w : V3 m) :
      Sparse.weight A X C Y Pairs L w.val *
        (χ w * ((mu (X+A*w.val^3) : ℂ) * (mu (Y+C*w.val^3) : ℂ))) =
      x*y * (Sparse.weight A X C Y Pairs L w.val * (χ w *
        (pelletProduct (W A X) A a w.val * pelletProduct (W C Y) C b w.val))) := by
    rw [hx' _ (hrow₁ w).1 (hrow₁ w).2, hy' _ (hrow₂ w).1 (hrow₂ w).2]
    ring
  simp_rw [hrewrite]
  rw [← mul_sum,norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) hxy) (by positivity)).trans hbound

end Chowla05

/- WideGCD05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

/-- Each moving label is squarefree and invertible against its own slope.
    No coprimality between the two labels is required. -/
structure WideFamily (A C : R3) (q : ℕ) (P : Finset (R3 × R3)) : Prop where
  valid : ∀ z ∈ P, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 A ∧
    IsCoprime z.2 C ∧ (z.1*z.2).natDegree = q

namespace WideFamily

variable {A X C Y E : R3} {m q N K : ℕ} {P : Finset (R3 × R3)}
  {L : R3 × R3 → ℂ} {z : R3 × R3}

noncomputable def common (z : R3 × R3) := EuclideanDomain.gcd z.1 z.2
noncomputable def trim (z : R3 × R3) : R3 × R3 :=
  (z.1, Classical.choose (EuclideanDomain.gcd_dvd_right z.1 z.2))

theorem left (h : common z = E) : E ∣ z.1 := h ▸ EuclideanDomain.gcd_dvd_left z.1 z.2

theorem right (h : common z = E) : z.2 = E*(trim z).2 := by
  rw [← h]
  exact Classical.choose_spec (EuclideanDomain.gcd_dvd_right z.1 z.2)

theorem restore (h : common z = E) : ((trim z).1,E*(trim z).2) = z :=
  Prod.ext rfl (right h).symm

theorem rel (hz : Squarefree z.2) (h : common z = E) :
    IsCoprime E (trim z).2 ∧ IsCoprime z.1 (trim z).2 := by
  rw [right h] at hz
  have hc := IsRelPrime.of_squarefree_mul hz
  refine ⟨hc.isCoprime,IsRelPrime.isCoprime ?_⟩
  intro p hp hp'
  refine hc ?_ hp'
  rw [← h,common,EuclideanDomain.gcd_eq_gcd_ab]
  have hd : p ∣ z.2 := by rw [right h]; exact hp'.mul_left _
  exact dvd_add (hp.mul_right _) (hd.mul_right _)

theorem trim_family (hP : WideFamily A C q P) (he : ∀ z ∈ P, common z = E) :
    Sparse.Family A C (q-E.natDegree) (P.image trim) := by
  constructor
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨ha,hb,hc,hd,hq⟩ := hP.valid z hz
  have h := he z hz
  have hh := (rel hb h).2
  rw [right h] at hb hd hq
  refine ⟨ha,hb.of_mul_right,hh,hc,hd.of_mul_left_right,?_⟩
  change (z.1*(trim z).2).natDegree = _
  rw [mul_left_comm,natDegree_mul hb.of_mul_left.ne_zero
    (mul_ne_zero ha.ne_zero hb.of_mul_right.ne_zero)] at hq
  omega

theorem trim_hit (hP : WideFamily A C q P) (hz : z ∈ P) (he : common z = E)
    (hd : E ∣ A*Y-C*X) (w : R3) :
    (z.1 ∣ X+A*w^3 ∧ z.2 ∣ Y+C*w^3) ↔
      ((trim z).1 ∣ X+A*w^3 ∧ (trim z).2 ∣ Y+C*w^3) := by
  obtain ⟨_,hs,hc,_,_⟩ := hP.valid z hz
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [right he] at h₂
    exact ⟨h₁,(dvd_mul_left _ _).trans h₂⟩
  rintro ⟨h₁,h₂⟩
  change z.1 ∣ X+A*w^3 at h₁
  refine ⟨h₁,?_⟩
  rw [right he]
  refine (rel hs he).1.mul_dvd ?_ h₂
  apply (hc.of_isCoprime_of_dvd_left (left he)).dvd_of_dvd_mul_left
  rw [show A*(Y+C*w^3) = (A*Y-C*X)+C*(X+A*w^3) by ring]
  exact dvd_add hd (((left he).trans h₁).mul_left _)

theorem trim_weight (hP : WideFamily A C q P) (he : ∀ z ∈ P, common z = E)
    (hd : E ∣ A*Y-C*X) (L : R3 × R3 → ℂ) (w : R3) :
    Sparse.weight A X C Y P L w =
      Sparse.weight A X C Y (P.image trim) (fun z => L (z.1,E*z.2)) w := by
  unfold Sparse.weight
  refine sum_bij (fun z _ => trim z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hp,hh⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ hp,(trim_hit hP hp (he z hp) hd w).mp hh⟩
  · intro a ha b hb hab
    exact (restore (he a (mem_filter.mp ha).1)).symm.trans
      ((congrArg (fun v : R3 × R3 => (v.1,E*v.2)) hab).trans (restore (he b (mem_filter.mp hb).1)))
  · intro v hv
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact ⟨z,mem_filter.mpr ⟨hz,(trim_hit hP hz (he z hz) hd w).mpr hh⟩,rfl⟩
  · intro z hz
    exact congrArg L (restore (he z (mem_filter.mp hz).1)).symm

/-- Split by the common divisor before invoking any cancellation estimate.
    Each common divisor that contributes divides the determinant. -/
theorem sum_bound [Fintype (V3 m)] {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hP : WideFamily A C q P) (hL : ∀ z ∈ P, ‖L z‖ ≤ 1)
    (hK : Sparse.DivCap N K) (hd : A*Y-C*X ≠ 0) (hn : (A*Y-C*X).natDegree ≤ N)
    (f : V3 m → ℂ)
    (h : ∀ d ≤ q, ∀ (T : Finset (R3 × R3)) (M : R3 × R3 → ℂ), Sparse.Family A C d T →
      (∀ z ∈ T, ‖M z‖ ≤ 1) →
      ‖∑ w : V3 m, Sparse.weight A X C Y T M w.val * f w‖ * U ≤ V) :
    ‖∑ w : V3 m, Sparse.weight A X C Y P L w.val * f w‖ * U ≤ (K:ℝ)*V := by
  let I := shortDivs (N+1) (A*Y-C*X)
  let T (E : R3) := P.filter fun z => common z = E
  have hsplit (w : R3) :
      Sparse.weight A X C Y P L w = ∑ E ∈ I, Sparse.weight A X C Y (T E) L w := by
    have hmap : ∀ z ∈ P.filter (fun z => z.1 ∣ X+A*w^3 ∧ z.2 ∣ Y+C*w^3), common z ∈ I := by
      intro z hz
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
      apply Sparse.shortDivs_mem hd hn
      rw [show A*Y-C*X = A*(Y+C*w^3)-C*(X+A*w^3) by ring]
      exact dvd_sub (((EuclideanDomain.gcd_dvd_right z.1 z.2).trans h₂).mul_left _)
        (((EuclideanDomain.gcd_dvd_left z.1 z.2).trans h₁).mul_left _)
    rw [Sparse.weight,←sum_fiberwise_of_maps_to hmap L]
    refine sum_congr rfl fun E _ => ?_
    simp only [Sparse.weight,T,filter_filter,and_comm]
  have hE (E : R3) (he : E ∈ I) :
      ‖∑ w : V3 m, Sparse.weight A X C Y (T E) L w.val * f w‖ * U ≤ V := by
    have hT : WideFamily A C q (T E) := ⟨fun z hz => hP.valid z (mem_filter.mp hz).1⟩
    have ht (z) (hz : z ∈ T E) : common z = E := (mem_filter.mp hz).2
    have hd' : E ∣ A*Y-C*X := (mem_filter.mp he).2
    simp_rw [trim_weight hT ht hd' L]
    refine h _ (Nat.sub_le q _) _ _ (trim_family hT ht) ?_
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [restore (ht z hz)]
    exact hL z (mem_filter.mp hz).1
  simp_rw [hsplit,sum_mul]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hU).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hE).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK _ hd hn (N+1)) hV

end WideFamily
end Chowla05

/- WidePair05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

noncomputable section

/-- Weighted divisor sum on a fixed static residue class. -/
def wideSum (mu : R3 → ℤ) (y : ℕ) (c : R3 → ℂ) (H F : R3) : ℂ :=
  if Squarefree F then
    ∑ M ∈ (monicDivisors05 (H*F)).filter (fun M => M.natDegree = y),
      c M * (mu ((H*F) /ₘ M) : ℂ)
  else 0

/-- Possible moving divisors of degree at most y. The restriction to units
    modulo the slope A is redundant once the row is primitive. -/
def wideLabels (A : R3) (y : ℕ) : Finset R3 :=
  (basisBox (y+1)).filter fun L => L.Monic ∧ Squarefree L ∧ IsCoprime L A

/-- This coefficient depends only on the label, the original weights and
    the static factors. It is independent of the short variable. -/
def wideCoeff (mu : R3 → ℤ) (y : ℕ) (c : R3 → ℂ) (H L : R3) : ℂ :=
  ∑ U ∈ (monicDivisors05 H).filter (fun U => U.natDegree+L.natDegree=y),
    c (U*L) * (mu (H /ₘ U) : ℂ) * (mu L : ℂ)

variable {mu : R3 → ℤ} {A H F L I G C X Y : R3} {y z K N : ℕ}
  {c d : R3 → ℂ} {B : ℝ}

theorem wideSum_box (mu : R3 → ℤ) (y : ℕ) (c : R3 → ℂ)
    (hH : H.Monic) (hF : F.Monic) :
    wideSum mu y c H F =
      if Squarefree F then
        ∑ M ∈ (countMonicBox y).filter (fun M => M ∣ H*F), c M * (mu ((H*F) /ₘ M) : ℂ)
      else 0 := by
  have h : (monicDivisors05 (H*F)).filter (fun M => M.natDegree = y) =
      (countMonicBox y).filter fun M => M ∣ H*F := by
    ext M
    rw [mem_filter,mem_monicDivisors05 (hH.mul hF).ne_zero,mem_filter,countMonicBox_mem]
    tauto
  rw [wideSum,h]

theorem mem_wideLabels :
    L ∈ wideLabels A y ↔ L.Monic ∧ L.natDegree ≤ y ∧ Squarefree L ∧ IsCoprime L A := by
  rw [wideLabels,mem_filter,basisBox_mem]
  constructor
  · rintro ⟨hl,hm,hs,hc⟩
    exact ⟨hm,Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hm.ne_zero).mpr hl),hs,hc⟩
  · rintro ⟨hm,hl,hs,hc⟩
    exact ⟨(natDegree_lt_iff_degree_lt hm.ne_zero).mp (Nat.lt_succ_of_le hl),hm,hs,hc⟩

/-- Exact separation of the weighted static and dynamic parts, retaining
    every moving divisor when the complementary row is squarefree. -/
theorem wideSum_eq (hmu : IsMobius3 mu) (hH : H.Monic) (hF : F.Monic)
    (hc : IsCoprime H F) (ha : IsCoprime F A) (y : ℕ) (c : R3 → ℂ) :
    wideSum mu y c H F = (mu F : ℂ) *
      ∑ L ∈ (wideLabels A y).filter (fun L => L ∣ F), wideCoeff mu y c H L := by
  by_cases hs : Squarefree F
  · rw [wideSum,ite_eq_left hs]
    let T := (wideLabels A y).filter fun L => L ∣ F
    let P := (T ×ˢ monicDivisors05 H).filter fun u => u.2.natDegree+u.1.natDegree=y
    have hh (u : R3 × R3) (hu : u ∈ P) : u.1.Monic ∧ u.1 ∣ F ∧
        u.2.Monic ∧ u.2 ∣ H ∧ u.2.natDegree+u.1.natDegree=y := by
      obtain ⟨h,h'⟩ := mem_filter.mp hu
      obtain ⟨ht,hh⟩ := mem_product.mp h
      obtain ⟨ht,hf⟩ := mem_filter.mp ht
      obtain ⟨hm,hd⟩ := (mem_monicDivisors05 hH.ne_zero).mp hh
      exact ⟨(mem_wideLabels.mp ht).1,hf,hm,hd,h'⟩
    trans ∑ u ∈ P, (mu F : ℂ) *
      (c (u.2*u.1) * (mu (H /ₘ u.2) : ℂ) * (mu u.1 : ℂ))
    · symm
      refine sum_bij (fun u _ => u.2*u.1) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hm,hd,hm',hd',he⟩ := hh u hu
        exact mem_filter.mpr ⟨(mem_monicDivisors05 (hH.mul hF).ne_zero).mpr
          ⟨hm'.mul hm,mul_dvd_mul hd' hd⟩,(hm'.natDegree_mul hm).trans he⟩
      · intro u hu v hv huv
        obtain ⟨_,hu₁,hm,hu₂,_⟩ := hh u hu
        obtain ⟨_,hv₁,hm',hv₂,_⟩ := hh v hv
        obtain ⟨h₂,h₁⟩ := monic_split_unique hc hm hu₂ hu₁ hm' hv₂ hv₁ huv
        exact Prod.ext h₁ h₂
      · intro M hM
        obtain ⟨hm,he⟩ := mem_filter.mp hM
        obtain ⟨hm,hd⟩ := (mem_monicDivisors05 (hH.mul hF).ne_zero).mp hm
        obtain ⟨U,L,hu,hU,hl,hf,rfl⟩ := monic_split_exists hH hF hm hd
        rw [hu.natDegree_mul hl] at he
        have ht : L ∈ T := mem_filter.mpr ⟨mem_wideLabels.mpr ⟨hl,by omega,
          hs.squarefree_of_dvd hf,ha.of_isCoprime_of_dvd_left hf⟩,hf⟩
        exact ⟨(L,U),mem_filter.mpr ⟨mem_product.mpr
          ⟨ht,(mem_monicDivisors05 hH.ne_zero).mpr ⟨hu,hU⟩⟩,he⟩,rfl⟩
      · intro u hu
        obtain ⟨hl,hf,hm,hd,_⟩ := hh u hu
        rw [mu05_split hmu hc hs hm hd hl hf, Int.cast_mul, Int.cast_mul]
        ring
    · unfold P
      rw [sum_filter,sum_product,mul_sum]
      refine sum_congr rfl fun L _ => ?_
      rw [wideCoeff,mul_sum,sum_filter]
  · rw [wideSum,ite_eq_right hs,((hmu F).2 hF.ne_zero).2 hs,Int.cast_zero,zero_mul]

theorem wideCoeff_norm (hmu : IsMobius3 mu) (hH : H.Monic) (hn : H.natDegree ≤ N)
    (hK : Sparse.DivCap N K) (hL : L.Monic) (hB : 0 ≤ B)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ B) :
    ‖wideCoeff mu y c H L‖ ≤ (K:ℝ)*B := by
  let T := (monicDivisors05 H).filter fun U => U.natDegree+L.natDegree=y
  have hcard : T.card ≤ K := by
    refine (card_le_card ?_).trans (hK H hH.ne_zero hn (N+1))
    intro U hu
    exact Sparse.shortDivs_mem hH.ne_zero hn
      ((mem_monicDivisors05 hH.ne_zero).mp (mem_filter.mp hu).1).2
  unfold wideCoeff
  refine (norm_sum_le _ _).trans ((sum_le_sum (s := T) (g := fun _ => B) ?_).trans ?_)
  · intro U hu
    obtain ⟨hm,he⟩ := mem_filter.mp hu
    have hM := ((mem_monicDivisors05 hH.ne_zero).mp hm).1
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (mu_bound hmu L)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans
        (hc _ (hM.mul hL) ((hM.natDegree_mul hL).trans he)))
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

theorem widePrimitive (h : IsCoprime X A) (w : R3) : IsCoprime (X+A*w^3) A := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a,b-a*w^3,?_⟩
  rw [show a*(X+A*w^3)+(b-a*w^3)*A = a*X+b*A by ring,h]

/-- Pointwise identity for the two moving labels, before taking norms. -/
theorem wideProduct (hmu : IsMobius3 mu) (hH : H.Monic) (hI : I.Monic)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (w : R3) (hF : (X+A*w^3).Monic) (hG : (Y+C*w^3).Monic)
    (hc : IsCoprime H (X+A*w^3)) (hd : IsCoprime I (Y+C*w^3))
    (y z : ℕ) (c d : R3 → ℂ) :
    wideSum mu y c H (X+A*w^3) * wideSum mu z d I (Y+C*w^3) =
      Sparse.weight A X C Y (wideLabels A y ×ˢ wideLabels C z)
        (fun u => wideCoeff mu y c H u.1 * wideCoeff mu z d I u.2) w *
        ((mu (X+A*w^3):ℂ) * (mu (Y+C*w^3):ℂ)) := by
  rw [wideSum_eq hmu hH hF hc (widePrimitive hA w),wideSum_eq hmu hI hG hd (widePrimitive hC w)]
  have he : (wideLabels A y ×ˢ wideLabels C z).filter
      (fun u => u.1 ∣ X+A*w^3 ∧ u.2 ∣ Y+C*w^3) =
      ((wideLabels A y).filter fun L => L ∣ X+A*w^3) ×ˢ
      ((wideLabels C z).filter fun L => L ∣ Y+C*w^3) := by
    ext u
    simp only [mem_filter,mem_product]
    tauto
  rw [Sparse.weight,he,sum_product]
  simp_rw [← mul_sum,← sum_mul]
  ring

end
end Chowla05


namespace Chowla05

open Chowla02 Polynomial Finset
open scoped Classical

variable {mu : R3 → ℤ} {A X C Y : R3}

theorem wideDet {P : R3} (h₁ : W A X ≠ 0) (h₂ : W C Y ≠ 0)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (hp : pelletOne (W A X) A (W C Y) C P Odd) :
    A*Y-C*X ≠ 0 := by
  intro he
  have heq := sub_eq_zero.mp he
  have ha : A ∣ C := hA.symm.dvd_of_dvd_mul_right (by rw [← heq]; exact dvd_mul_right _ _)
  have hc : C ∣ A := hC.symm.dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_right _ _)
  have hw : A^2 * W C Y = C^2 * W A X := by
    have h := W_pair_det A C 1 X Y
    rw [mul_one,mul_one,mul_one,he,show W (A*C) 0 = 0 by simp [W]] at h
    exact sub_eq_zero.mp h
  rcases hp with ⟨hp,hn,_⟩ | ⟨hp,hn,_⟩
  · obtain ⟨hm,hi,hd,hp⟩ := (pelletAvoid_iff h₁).mp hp
    refine hn ((pelletAvoid_iff h₂).mpr ⟨hm,hi,?_,fun h => hp (h.trans hc)⟩)
    apply (show IsCoprime P (A^2) from (hi.coprime_iff_not_dvd.mpr hp).pow_right).dvd_of_dvd_mul_left
    rw [hw]
    exact hd.mul_left _
  · obtain ⟨hm,hi,hd,hp⟩ := (pelletAvoid_iff h₂).mp hp
    refine hn ((pelletAvoid_iff h₁).mpr ⟨hm,hi,?_,fun h => hp (h.trans ha)⟩)
    apply (show IsCoprime P (C^2) from (hi.coprime_iff_not_dvd.mpr hp).pow_right).dvd_of_dvd_mul_left
    rw [← hw]
    exact hd.mul_left _

variable {Z : Finset R3} {m W₀ U k r N K q : ℕ}
  {Pairs : Finset (R3 × R3)} {L : R3 × R3 → ℂ} [Fintype (V3 m)]

/-- The short estimate with two possibly noncoprime moving labels. -/
theorem widePairShort
    (hmu : IsMobius3 mu)
    (hP : WideFamily A C q Pairs) (hL : ∀ z ∈ Pairs, ‖L z‖ ≤ 1)
    (h₁ : W A X ≠ 0) (h₂ : W C Y ≠ 0)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (ha : A.natDegree ≤ 6*m) (hX : X.natDegree ≤ 6*m)
    (hb₀ : C.natDegree ≤ 6*m) (hY : Y.natDegree ≤ 6*m)
    (hK : Sparse.DivCap N K) (hn : 12*m ≤ N)
    (hdq : q+4*U ≤ m) (hW : 0 < W₀) (hWU : W₀ ≤ U)
    (hk : (W A X).natDegree+(W C Y).natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hZ : ∀ P ∈ Z, pelletOne (W A X) A (W C Y) C P Odd)
    (hlo : ∀ P ∈ Z, W₀ ≤ P.natDegree) (hhi : ∀ P ∈ Z, P.natDegree ≤ U)
    (hdis : ∀ P ∈ FqtPellet.avoid (W A X) A, P ∈ FqtPellet.avoid (W C Y) C →
      P.natDegree ≤ U)
    (hl : 2*q+W₀ ≤ ∑ P ∈ Z,P.natDegree)
    (hu : (W A X).natDegree+(W C Y).natDegree+6*U+2*q+W₀ ≤ 4*m+∑ P ∈ Z,P.natDegree)
    (hrow₁ : ∀ w : V3 m, (X+A*w.val^3).Monic ∧ (X+A*w.val^3).natDegree = X.natDegree)
    (hrow₂ : ∀ w : V3 m, (Y+C*w.val^3).Monic ∧ (Y+C*w.val^3).natDegree = Y.natDegree)
    (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, Sparse.weight A X C Y Pairs L w.val *
       (χ w * ((mu (X+A*w.val^3) : ℂ) * (mu (Y+C*w.val^3) : ℂ)))‖ *
        3^(m/Sparse.fixedDen r (k+1)) ≤
      (K:ℝ)*((Sparse.fixedConstant r (k+1)+(2*k+8*r)*(K:ℝ)^2) * 3^m) := by
  have hne : Z.Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hl
    omega
  obtain ⟨P,hp⟩ := hne
  have hd := wideDet h₁ h₂ hA hC (hZ P hp)
  have hN : (A*Y-C*X).natDegree ≤ N := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  have := Sparse.fixedConstant_pos r (k+1)
  refine WideFamily.sum_bound (by positivity) (by positivity) hP hL hK hd hN
    (fun w : V3 m => χ w * ((mu (X+A*w.val^3) : ℂ) * (mu (Y+C*w.val^3) : ℂ))) ?_
  intro d hd' T M hT hM
  exact wideShort hmu hT hM h₁ h₂ hA hC ha hX hb₀ hY hK (by omega) (by omega)
    hW hWU hk hr hm hZ hlo hhi hdis (by omega) (by omega) hrow₁ hrow₂ χ

end Chowla05

namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {A X C Y : R3} {m y z : ℕ} [Fintype (V3 m)]

/-- Group by the combined moving degree and rescale arbitrary coefficients.
    Only the y+z+1 possible degrees are paid for here. -/
theorem wideDegreeBound {U V R : ℝ} (hU : 0 ≤ U) (hR : 0 < R)
    (M : R3 × R3 → ℂ) (hM : ∀ u ∈ wideLabels A y ×ˢ wideLabels C z, ‖M u‖ ≤ R)
    (f : V3 m → ℂ)
    (h : ∀ q ≤ y+z, ∀ (T : Finset (R3 × R3)) (L : R3 × R3 → ℂ), WideFamily A C q T →
      (∀ u ∈ T, ‖L u‖ ≤ 1) →
      ‖∑ w : V3 m, Sparse.weight A X C Y T L w.val * f w‖ * U ≤ V) :
    ‖∑ w : V3 m, Sparse.weight A X C Y (wideLabels A y ×ˢ wideLabels C z) M w.val *
       f w‖ * U ≤ ((y+z+1:ℕ):ℝ)*(R*V) := by
  let P := wideLabels A y ×ˢ wideLabels C z
  let e (u : R3 × R3) := (u.1*u.2).natDegree
  let T (q : ℕ) := P.filter fun u => e u = q
  let L (u : R3 × R3) := M u / (R:ℂ)
  have hL (u : R3 × R3) (hu : u ∈ P) : ‖L u‖ ≤ 1 := by
    rw [show L u = _ from (rfl : L u = M u / (R:ℂ)),
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (div_le_one hR).mpr (hM u hu)
  have hT (q : ℕ) : WideFamily A C q (T q) := by
    constructor
    intro u hu
    obtain ⟨hp,he⟩ := mem_filter.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨_,_,ha,ha'⟩ := mem_wideLabels.mp ha
    obtain ⟨_,_,hb,hb'⟩ := mem_wideLabels.mp hb
    exact ⟨ha,hb,ha',hb',he⟩
  have he (w : R3) : Sparse.weight A X C Y P M w =
      ∑ q ∈ range (y+z+1), (R:ℂ)*Sparse.weight A X C Y (T q) L w := by
    have hmap : ∀ u ∈ P.filter (fun u => u.1 ∣ X+A*w^3 ∧ u.2 ∣ Y+C*w^3),
        e u ∈ range (y+z+1) := by
      intro u hu
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hu).1
      exact mem_range.mpr (Nat.lt_succ_of_le
        (natDegree_mul_le_of_le (mem_wideLabels.mp ha).2.1 (mem_wideLabels.mp hb).2.1))
    rw [Sparse.weight,←sum_fiberwise_of_maps_to hmap M]
    refine sum_congr rfl fun q _ => ?_
    rw [Sparse.weight,mul_sum]
    refine sum_congr ?_ fun u _ => ?_
    · simp only [T,filter_filter,and_comm]
    · exact (mul_div_cancel₀ (M u) (by exact_mod_cast hR.ne' : (R:ℂ) ≠ 0)).symm
  change ‖∑ w : V3 m, Sparse.weight A X C Y P M w.val * f w‖ * U ≤ _
  simp_rw [he,sum_mul,mul_assoc (R:ℂ)]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hU).trans ?_
  rw [sum_mul]
  have hc : (∑ _q ∈ range (y+z+1), R*V) = ((y+z+1:ℕ):ℝ)*(R*V) := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [← hc]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h q (Nat.le_of_lt_succ (mem_range.mp hq)) (T q) L
    (hT q) (fun u hu => hL u (mem_filter.mp hu).1)) hR.le

variable {mu : R3 → ℤ} {Z : Finset R3} {W₀ U k r N K : ℕ}
  {H I : R3} {c d : R3 → ℂ} {B : ℝ}

/-- The full weighted estimate on a static residue class. The original
    coefficients may depend arbitrarily on the labels of each row. -/
theorem wideDynamic
    (hmu : IsMobius3 mu)
    (hH : H.Monic) (hI : I.Monic) (hHn : H.natDegree ≤ N) (hIn : I.natDegree ≤ N)
    (hB : 0 < B) (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ B)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ B)
    (h₁ : W A X ≠ 0) (h₂ : W C Y ≠ 0)
    (hA : IsCoprime X A) (hC : IsCoprime Y C)
    (ha : A.natDegree ≤ 6*m) (hX : X.natDegree ≤ 6*m)
    (hb₀ : C.natDegree ≤ 6*m) (hY : Y.natDegree ≤ 6*m)
    (hK : Sparse.DivCap N K) (hn : 12*m ≤ N)
    (hdq : y+z+4*U ≤ m) (hW : 0 < W₀) (hWU : W₀ ≤ U)
    (hk : (W A X).natDegree+(W C Y).natDegree ≤ k*U)
    (hr : 0 < r) (hm : 2*m ≤ r*W₀)
    (hZ : ∀ P ∈ Z, pelletOne (W A X) A (W C Y) C P Odd)
    (hlo : ∀ P ∈ Z, W₀ ≤ P.natDegree) (hhi : ∀ P ∈ Z, P.natDegree ≤ U)
    (hdis : ∀ P ∈ FqtPellet.avoid (W A X) A, P ∈ FqtPellet.avoid (W C Y) C →
      P.natDegree ≤ U)
    (hl : 2*(y+z)+W₀ ≤ ∑ P ∈ Z,P.natDegree)
    (hu : (W A X).natDegree+(W C Y).natDegree+6*U+2*(y+z)+W₀ ≤ 4*m+∑ P ∈ Z,P.natDegree)
    (hrow₁ : ∀ w : V3 m, (X+A*w.val^3).Monic ∧ (X+A*w.val^3).natDegree = X.natDegree)
    (hrow₂ : ∀ w : V3 m, (Y+C*w.val^3).Monic ∧ (Y+C*w.val^3).natDegree = Y.natDegree)
    (hfix₁ : ∀ w : V3 m, IsCoprime H (X+A*w.val^3))
    (hfix₂ : ∀ w : V3 m, IsCoprime I (Y+C*w.val^3))
    (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, χ w *
       (wideSum mu y c H (X+A*w.val^3) * wideSum mu z d I (Y+C*w.val^3))‖ *
        3^(m/Sparse.fixedDen r (k+1)) ≤
      ((y+z+1:ℕ):ℝ)*(((K:ℝ)*B)^2 *
        ((K:ℝ)*((Sparse.fixedConstant r (k+1)+(2*k+8*r)*(K:ℝ)^2)*3^m))) := by
  let M (u : R3 × R3) := wideCoeff mu y c H u.1 * wideCoeff mu z d I u.2
  have hM (u) (hu : u ∈ wideLabels A y ×ˢ wideLabels C z) :
      ‖M u‖ ≤ ((K:ℝ)*B)^2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hu
    unfold M
    rw [norm_mul,sq]
    exact mul_le_mul
      (wideCoeff_norm hmu hH hHn hK (mem_wideLabels.mp hl).1 hB.le hc)
      (wideCoeff_norm hmu hI hIn hK (mem_wideLabels.mp hr).1 hB.le hd)
      (norm_nonneg _) (by positivity)
  have hKpos : 0 < K := (card_pos.mpr (show (shortDivs (N+1) H).Nonempty from
    ⟨H,Sparse.shortDivs_mem hH.ne_zero hHn (dvd_refl _)⟩)).trans_le (hK H hH.ne_zero hHn _)
  let f (w : V3 m) := χ w * ((mu (X+A*w.val^3) : ℂ) * (mu (Y+C*w.val^3) : ℂ))
  have he (w : V3 m) :
      χ w * (wideSum mu y c H (X+A*w.val^3) * wideSum mu z d I (Y+C*w.val^3)) =
      Sparse.weight A X C Y (wideLabels A y ×ˢ wideLabels C z) M w.val * f w := by
    rw [wideProduct hmu hH hI hA hC w.val (hrow₁ w).1 (hrow₂ w).1 (hfix₁ w) (hfix₂ w)]
    exact mul_left_comm _ _ _
  simp_rw [he]
  refine wideDegreeBound (by positivity) (by positivity) M hM f ?_
  intro q hq T L hT hL
  exact widePairShort hmu hT hL h₁ h₂ hA hC ha hX hb₀ hY hK hn (by omega)
    hW hWU hk hr hm hZ hlo hhi hdis (by omega) (by omega) hrow₁ hrow₂ χ

end Chowla05

/- PairRow05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def gamma (mu : R3 → ℤ) (d : ℕ) (c : R3 → ℂ) (f : R3) : ℂ :=
  ∑ M ∈ (monicDivisors05 f).filter (fun M => M.natDegree = d),
    c M * (mu (f /ₘ M) : ℂ)

def portion (mu : R3 → ℤ) (d : ℕ) (c : R3 → ℂ) (U H f : R3) : ℂ :=
  if LocalHit U H f then wideSum mu d c H (f /ₘ H) else 0

variable {a b i j f g A U H : R3} {m n y k : ℕ}

theorem portion_eq (mu : R3 → ℤ) (d : ℕ) (c : R3 → ℂ) (hm : H.Monic) :
    portion mu d c U H f =
    if LocalHit U H f ∧ Squarefree (f /ₘ H) then gamma mu d c f else 0 := by
  by_cases h : LocalHit U H f
  · have he : H*(f /ₘ H) = f := by
      obtain ⟨x,hx⟩ := h.1
      rw [hx,mul_divByMonic_cancel_left _ hm]
    simp only [portion,h,ite_true,wideSum,he,true_and,gamma]
  · simp only [portion,h,false_and,ite_false]

theorem portion_sum (mu : R3 → ℤ) (d : ℕ) (c : R3 → ℂ)
    (hf : f.Monic) (ha : a.Monic) (hb : b.Monic) (hp : Powerful05 a) :
    (∑ i ∈ extras a b, portion mu d c (a*b) (a*i) f) =
      if tailHit a f then gamma mu d c f else 0 := by
  refine (sum_congr rfl (fun i hi => portion_eq mu d c (U := a*b) (f := f)
    (extra_product ha hb hi).1)).trans ?_
  exact extra_point hf ha hb hp _

theorem pair_split (mu : R3 → ℤ) (d e k : ℕ) (c v : R3 → ℂ)
    (hf : f.Monic) (hg : g.Monic) :
    (∑ a ∈ tailBox k, ∑ b ∈ tailBox k, ∑ i ∈ extras a b, ∑ j ∈ extras b a,
      portion mu d c (a*b) (a*i) f * portion mu e v (a*b) (b*j) g) =
      (if tailLarge k f then 0 else gamma mu d c f) *
        (if tailLarge k g then 0 else gamma mu e v g) := by
  rw [← tail_point hf,← tail_point hg,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hma,hpa,_⟩ := mem_tailBox.mp ha
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hmb,hpb,_⟩ := mem_tailBox.mp hb
  rw [← portion_sum mu d c hf hma hmb hpa,← portion_sum mu e v hg hmb hma hpb,
    mul_comm b a,sum_mul]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

theorem portion_step (mu : R3 → ℤ) (y : ℕ) (c : R3 → ℂ) (A w : R3)
    (hm : H.Monic) (hh : H ∣ U) (hf : LocalHit U H f) :
    portion mu y c U H (f+A*(U*w)^3) =
      wideSum mu y c H (f /ₘ H+step A U H*w^3) := by
  rw [portion,ite_eq_left ((step_live A w hm hh).mpr hf),step_quot A w hm hh hf.1]

theorem step_degree (A U : R3) (hm : H.Monic) :
    (step A U H).natDegree ≤ A.natDegree + 3*U.natDegree := by
  have h : (U /ₘ H).natDegree ≤ U.natDegree := by
    rw [natDegree_divByMonic _ hm]
    exact Nat.sub_le _ _
  refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (le_refl A.natDegree) h)
    (natDegree_pow_le (n := 2) (p := U))).trans ?_
  omega

theorem step_row (A : R3) (hm : H.Monic) (hh : H ∣ U) (hf : LocalHit U H f)
    (hrow : ∀ w : V3 m, (f+A*(U*w.val)^3).Monic ∧ (f+A*(U*w.val)^3).natDegree = f.natDegree) :
    ∀ w : V3 m, (f /ₘ H+step A U H*w.val^3).Monic ∧
      (f /ₘ H+step A U H*w.val^3).natDegree = (f /ₘ H).natDegree := by
  intro w
  obtain ⟨h₁,h₂⟩ := hrow w
  constructor
  · rw [step_change A w.val hm hh hf.1] at h₁
    exact hm.of_mul_monic_left h₁
  · rw [← step_quot A w.val hm hh hf.1,natDegree_divByMonic _ hm,h₂,natDegree_divByMonic _ hm]

theorem step_fix (A : R3) (hm : H.Monic) (hh : H ∣ U) (hf : LocalHit U H f) (w : R3) :
    IsCoprime H (f /ₘ H+step A U H*w^3) := by
  rw [← step_quot A w hm hh hf.1]
  exact ((step_live A w hm hh).mpr hf).2.of_isCoprime_of_dvd_left hh

end
end Chowla05

/- PairCore05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

/-- Here m is the shortened cubic-shift dimension, after reserving a
common allowance for the repeated prime powers in both rows. -/
structure PairBudget (n x y z r t m k l : ℕ) : Prop where
  hr : 100 ≤ r
  hrn : r ≤ n
  hmn : m ≤ n
  hlen : n ≤ 6*m
  hstep : x+2*r ≤ 6*m
  hdim : y+z+4*(r/2) ≤ m
  hk : 2*(n+x+2*r) ≤ k*(r/2)
  hl : 0 < l
  hm : 2*m ≤ l*(r/10)
  hlo : 2*(y+z)+r/10 ≤ t+t
  hhi : 2*(n+x+2*r)+6*(r/2)+2*(y+z)+r/10 ≤ 4*m+(t+t)

variable {n x y z r t m k l K : ℕ} {U H I A B F G : R3}
  {mu : R3 → ℤ} {c d : R3 → ℂ} {C : ℝ} {S T : Finset R3}

theorem pair_budget (hn : 6*x ≤ n) (hr : 100 ≤ r) (hrn : 1000*r ≤ n)
    (h₀ : n ≤ 3*m+x+2*r) (h₁ : 3*m+x ≤ n+2) (h₂ : 6*z+50*r ≤ n-x)
    (hy : y ≤ z)
    (hcase : (7*x+6*z+200*r ≤ n ∧ t = 2*(m+r/100)-50*r) ∨
      (2*m+10*r ≤ t ∧ m+2*x+2*z+10*r ≤ t))
    (hk : 4*n ≤ k*(r/2)) (hl : 0 < l) (hm : 2*n ≤ l*(r/10)) :
    PairBudget n x y z r t m k l := by
  constructor <;> omega

theorem step_lengths (R : PairBudget n x y z r t m k l)
    (hm : H.Monic) (hu : U.natDegree < r/10) (ha : A.natDegree ≤ x+r)
    (hf : F.natDegree = n) :
    (step A U H).natDegree ≤ 6*m ∧ (F /ₘ H).natDegree ≤ 6*m ∧
      (W (step A U H) (F /ₘ H)).natDegree ≤ n+x+2*r := by
  have hA := step_degree A U hm
  have hF : (F /ₘ H).natDegree ≤ n := by rw [natDegree_divByMonic _ hm,hf]; omega
  have hw := W_natDegree_le (step A U H) (F /ₘ H)
  have := R.hlen
  have := R.hstep
  omega

def pairCost (y z k l K : ℕ) (C : ℝ) : ℝ :=
  ((y+z+1:ℕ):ℝ) * (((K:ℝ)*C)^2 *
    ((K:ℝ)*(Sparse.fixedConstant l (k+1)+(2*k+8*l)*(K:ℝ)^2)))

theorem pairCost_nonneg (y z k l K : ℕ) (C : ℝ) : 0 ≤ pairCost y z k l K C := by
  have := Sparse.fixedConstant_pos l (k+1)
  unfold pairCost
  positivity

theorem shifted_pair (R : PairBudget n x y z r t m k l) [Fintype (V3 m)]
    (hmu : IsMobius3 mu) (hK : Sparse.DivCap (12*n) K) (hC : 0 < C)
    (hc : ∀ M : R3, M.Monic → M.natDegree = y → ‖c M‖ ≤ C)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ C)
    (hu : U.Monic) (hU : U.natDegree < r/10)
    (hm : H.Monic) (hi : I.Monic) (hh : H ∣ U) (hh' : I ∣ U)
    (ha : A.natDegree ≤ x+r) (hb : B.natDegree ≤ x+r)
    (hf : F.natDegree = n) (hg : G.natDegree = n)
    (h₁ : ActiveSet (r/10) (r/2) A F S) (h₂ : ActiveSet (r/10) (r/2) B G T)
    (hs : (∑ P ∈ S,P.natDegree) = t) (ht : (∑ P ∈ T,P.natDegree) = t)
    (hsep : Separate (r/10) A F B G)
    (hA : IsCoprime F A) (hB : IsCoprime G B)
    (hrow : ∀ w : V3 m, (F+A*(U*w.val)^3).Monic ∧ (F+A*(U*w.val)^3).natDegree = F.natDegree)
    (hrow' : ∀ w : V3 m, (G+B*(U*w.val)^3).Monic ∧ (G+B*(U*w.val)^3).natDegree = G.natDegree)
    (χ : AddChar (V3 m) ℂ) :
    ‖∑ w : V3 m, χ w *
      (portion mu y c U H (F+A*(U*w.val)^3) * portion mu z d U I (G+B*(U*w.val)^3))‖ *
      3^(m/Sparse.fixedDen l (k+1)) ≤ pairCost y z k l K C * 3^m := by
  have hpos := mul_nonneg (pairCost_nonneg y z k l K C) (by positivity : 0 ≤ (3:ℝ)^m)
  by_cases h₀ : LocalHit U H F
  · by_cases h₀' : LocalHit U I G
    · simp_rw [portion_step mu y c A _ hm hh h₀,portion_step mu z d B _ hi hh' h₀']
      obtain ⟨h₃,h₄,d₁⟩ := step_lengths R hm hU ha hf
      obtain ⟨h₅,h₆,d₂⟩ := step_lengths R hi hU hb hg
      have hsum : (∑ P ∈ S ∪ T,P.natDegree) = t+t := by
        rw [sum_union (hsep.disjoint h₁ h₂),hs,ht]
      have hdis := hsep.shift h₁.nz h₂.nz hu hU hm hi hh hh' h₀.1 h₀'.1
      have hn : U.natDegree ≤ 12*n := by have := R.hrn; omega
      have hhr := R.hr
      have hwu : r/10 ≤ r/2 := by omega
      have he := wideDynamic hmu hm hi ((natDegree_le_of_dvd hh hu.ne_zero).trans hn)
        ((natDegree_le_of_dvd hh' hu.ne_zero).trans hn) hC hc hd
        (step_W_ne hu hm hh h₀.1 h₁.nz) (step_W_ne hu hi hh' h₀'.1 h₂.nz)
        (step_coprime hm hh h₀ hA) (step_coprime hi hh' h₀' hB)
        h₃ h₄ h₅ h₆ hK (Nat.mul_le_mul_left _ R.hmn) R.hdim
        (by omega : 0 < r/10) hwu
        ((add_le_add d₁ d₂).trans (by rw [← two_mul]; exact R.hk)) R.hl R.hm
        (pair_active h₁ h₂ hsep hu hU hm hi hh hh' h₀.1 h₀'.1)
        (fun P hP => (mem_union.mp hP).elim (h₁.lo P) (h₂.lo P))
        (fun P hP => (mem_union.mp hP).elim (h₁.hi P) (h₂.hi P))
        (fun P hp hp' => (hdis P hp hp').le.trans hwu) (by rw [hsum]; exact R.hlo)
        (by rw [hsum]; have := R.hhi; clear * - this d₁ d₂; omega)
        (step_row A hm hh h₀ hrow) (step_row B hi hh' h₀' hrow')
        (fun w => step_fix A hm hh h₀ w.val) (fun w => step_fix B hi hh' h₀' w.val) χ
      unfold pairCost
      simpa only [mul_assoc] using he
    · simp only [portion,step_live B _ hi hh',h₀',ite_false,mul_zero,sum_const_zero,
        norm_zero,zero_mul]
      exact hpos
  · simp only [portion,step_live A _ hm hh,h₀,ite_false,zero_mul,mul_zero,sum_const_zero,
      norm_zero]
    exact hpos

end
end Chowla05

/- SingleDual -/
namespace Chowla05.Single
open Chowla02 Polynomial Finset
open scoped Classical

variable {n x N r m t u j l k K : ℕ} {p D a Z q : R3}

noncomputable def phase (Z U B : R3) : ℂ := ZMod.stdAddChar (-res3 (Z^2) (B*U))

theorem phase_norm (Z U B : R3) : ‖phase Z U B‖ = 1 :=
  AddChar.norm_apply _ _

theorem dual (hZ : Z.Monic) (hc : IsCoprime Z (derivative Z))
    (hD : IsCoprime Z D) (hu : IsCoprime Z (p*q)) (a : R3)
    (χ : AddChar (V3 N) ℂ) (hp : p.natDegree ≤ j) (hj : j+3*q.natDegree ≤ N)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    ∃ U : R3, Z^2 ∣ D*q^3*U - (D*X^N+a) ∧
      dualRemainder p D 1 a 0 (⟨Z,hZ⟩,⟨1,monic_one⟩) χ =
        ∑ B ∈ resBox Z 1 p q j χ, phase Z U B := by
  obtain ⟨I,U,_,hU,he⟩ := dualRemainder_short hZ (monic_one (R := ZMod 3))
    (by simpa using hc) (M := D) (by simpa using hD) (L := 1) ⟨1,0,by simp⟩
    (p := p) (q := q) (by simpa using hu) a 0 χ hp hj hχ
  have hz (V : R3) : res3 1 V = 0 := by
    rw [res3_congr monic_one (show (1:R3) ∣ V-0 from one_dvd _),res3_zero]
  refine ⟨U,by simpa using hU,?_⟩
  rw [he]
  exact sum_congr rfl fun B _ => by simp only [resPhase,phase,mul_one,hz,sub_zero]

noncomputable def kernelBox (l : ℕ) : Finset R3 :=
  ((basisBox ((l+2)/3)) ×ˢ (basisBox ((l+1)/3))).image
    fun y => y.1^3*1 + y.2^3*X

theorem kernel_mem {F : R3} (h : hasseDeriv 2 F = 0) (hd : F.degree < l) :
    F ∈ kernelBox l := by
  have hw : W 1 X = 1 := by simp [W,hasseDeriv_one]
  obtain ⟨⟨c,d⟩,he,_⟩ := (basis_iff (V := F) one_ne_zero ⟨1,0,by simp⟩ hw).mp
    (by simpa using h)
  change F = c^3*1+d^3*X at he
  rw [he] at hd
  have hsz := (basis_size_iff one_ne_zero (X_ne_zero (R := ZMod 3)) (by simp)).mp hd
  refine mem_image.mpr ⟨(c,d),mem_product.mpr ⟨(basisBox_mem _ _).mpr ?_,
    (basisBox_mem _ _).mpr ?_⟩,he.symm⟩
  · simpa using hsz.1
  · simpa using hsz.2

theorem kernel_card (l : ℕ) : (kernelBox l).card ≤ 3^((l+2)/3+(l+1)/3) := by
  unfold kernelBox
  refine card_image_le.trans ?_
  rw [card_product,basisBox_card,basisBox_card,pow_add]

/-- The product p Z B identifies both factors once its divisor Z is known. -/
theorem pair_count {α : Type} (S : Finset α) (z b : α → R3) (hp : p ≠ 0)
    (hh : ∀ i ∈ S, ∀ i' ∈ S, z i = z i' → b i = b i' → i = i')
    (hz : ∀ i ∈ S, z i ≠ 0 ∧ b i ≠ 0 ∧ (p*z i*b i).degree < l ∧
      hasseDeriv 2 (p*z i*b i) = 0)
    (hd : Sparse.DivCap l K) : S.card ≤ 3^((l+2)/3+(l+1)/3)*K := by
  refine (Sparse.card_via S (kernelBox l) (fun i => p*z i*b i) K
    (fun i hi => kernel_mem (hz i hi).2.2.2 (hz i hi).2.2.1) ?_).trans
    (Nat.mul_le_mul_right _ (kernel_card _))
  intro F _
  by_cases hF : F ≠ 0 ∧ F.natDegree ≤ l
  · refine (card_le_card_of_injOn z ?_ ?_).trans (hd F hF.1 hF.2 (l+1))
    · intro i hi
      apply Sparse.shortDivs_mem hF.1 hF.2
      rw [← (mem_filter.mp hi).2]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    intro i hi i' hi' he
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hi',h₂⟩ := mem_filter.mp hi'
    apply hh i hi i' hi' he
    rw [← he] at h₂
    exact mul_left_cancel₀ (mul_ne_zero hp (hz i hi).1) (h₁.trans h₂.symm)
  · have he : S.filter (fun i => p*z i*b i = F) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      rw [← he] at hF
      obtain ⟨hz',hb',hl,_⟩ := hz i hi'
      have hne := mul_ne_zero (mul_ne_zero hp hz') hb'
      exact hF ⟨hne,((natDegree_lt_iff_degree_lt hne).mpr hl).le⟩
    rw [he,card_empty]
    exact Nat.zero_le _

theorem res_count (T : Finset R3) (χ : AddChar (V3 N) ℂ) (hp : p ≠ 0)
    (hpr : p.natDegree = r) (hz : ∀ Z ∈ T, Z.Monic ∧ Z.natDegree = t)
    (hl : l = r+t+(2*t-j)) (hd : Sparse.DivCap l K) :
    ∑ Z ∈ T, (resBox Z 1 p q j χ).card ≤ 3^((l+2)/3+(l+1)/3)*K := by
  rw [← card_sigma]
  refine pair_count _ Sigma.fst (fun y => y.2) hp ?_ ?_ hd
  · rintro ⟨Z,B⟩ _ ⟨Z',B'⟩ _ (he : Z = Z') (he' : B = B')
    rw [he,he']
  rintro ⟨Z,B⟩ hy
  obtain ⟨hZ,hB⟩ := mem_sigma.mp hy
  obtain ⟨hn,hb,hw,_⟩ := (resBox_mem _ _ _ _ _ _ _).mp hB
  obtain ⟨hm,hd'⟩ := hz Z hZ
  refine ⟨hm.ne_zero,hn,?_,?_⟩
  · change (p*Z*B).degree < l
    simp only [mul_one,hd'] at hb
    change B.natDegree+j < 2*t at hb
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (mul_ne_zero hp hm.ne_zero) hn),
      natDegree_mul (mul_ne_zero hp hm.ne_zero) hn,natDegree_mul hp hm.ne_zero,hpr,hd']
    change r+t+B.natDegree < l
    omega
  · simpa only [mul_one,← mul_assoc,mul_comm Z p] using hw

end Chowla05.Single

/- SingleBand -/
namespace Chowla05.Single
open Chowla02 Polynomial Finset
open scoped Classical

variable {n x N r m t u : ℕ} {D a Z F p q : R3} {T : Finset R3}

def fee (n r : ℕ) := (poolPrice n)^(10*n/r)

structure Band (n r t : ℕ) (D : R3) (T : Finset R3) : Prop where
  supply : 3^t ≤ fee n r * T.card
  monic : ∀ Z ∈ T, Z.Monic ∧ Z.natDegree = t
  sep : ∀ Z ∈ T, IsCoprime Z (derivative Z) ∧ IsCoprime Z D
  factors : ∀ Z ∈ T, ∃ U : Finset R3, Z = (∏ P ∈ U,P) ∧
    ∀ P ∈ U, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r

theorem Params.hr (H : Params n x N r m t u) : 10000 ≤ r :=
  (Nat.mul_le_mul_left 10000 H.pos).trans H.small

theorem Params.rn (H : Params n x N r m t u) : r ≤ n := by
  have := H.total
  have := H.length
  omega

theorem Params.ht (H : Params n x N r m t u) : 3*r ≤ t ∧ t ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := H
  omega

theorem Params.supply (H : Params n x N r m t u) :
    100*(n+1)*n ≤ 3^(r/10) := by
  have hh : 100*(n+1)*n ≤ (poolPrice n)^2 := by
    unfold poolPrice
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]
  refine hh.trans ((Nat.pow_le_pow_right (poolPrice_pos n) ((by decide : 2 ≤ 20).trans
    (Nat.le_add_left 20 (100*n/r)))).trans (H.price.trans ?_))
  apply Nat.pow_le_pow_right (by decide)
  have := H.small
  omega

theorem band_exists (H : Params n x N r m t u) (hD : D ≠ 0) (hd : D.natDegree = x) :
    ∃ T, Band n r t D T := by
  have hr := H.hr
  obtain ⟨j,k,q,hj,hjq,hq,_,he,hk⟩ := exists_degree_split (by omega : 100 ≤ r) H.ht.1
  have hn := H.ht.2
  have hj' : 0 < j := by omega
  have hq' : q ≤ n := by have := H.rn; omega
  have hk' : k ≤ n := by have := Nat.mul_le_mul_left k hj'; omega
  refine ⟨poolBand j q k D,?_⟩
  constructor
  · rw [he]
    have h₀ : D.natDegree ≤ 10*n := by have := H.total; omega
    have h₁ := poolBand_lower hj' hjq hq' hk' hD h₀
      (H.supply.trans (Nat.pow_le_pow_right (by decide) (by omega : r/10 ≤ j)))
    refine h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poolPrice_pos n)
      ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (hk.trans ?_))))
    omega
  · intro Z hz
    obtain ⟨hm,hd',_⟩ := poolBand_spec (H := D) (j := j) (q := q) (t := k) hjq hz
    exact ⟨hm,hd'.trans he.symm⟩
  · intro Z hz
    obtain ⟨_,_,hs,hc,_⟩ := poolBand_spec (H := D) (t := k) hjq hz
    exact ⟨PerfectField.separable_iff_squarefree.mpr hs,hc⟩
  · intro Z hz
    obtain ⟨_,_,_,_,_,U,hu,hU⟩ := poolBand_spec (H := D) (t := k) hjq hz
    refine ⟨U,hu,fun P hp => ?_⟩
    obtain ⟨hm,hi,hp'⟩ := hU P hp
    exact ⟨hm,hi,by omega,by omega⟩

theorem Band.pos (B : Band n r t D T) : 0 < T.card := by
  have h := B.supply
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
  exact (by positivity : 0 < 3^t).not_ge h

theorem Band.witness (B : Band n r t D T) (hz : Z ∈ T) (hd : Z ∣ F) : Witness r t D F := by
  obtain ⟨U,he,hU⟩ := B.factors Z hz
  refine ⟨U,?_,fun P hp => ?_⟩
  · rw [← natDegree_prod U (fun p => p) (fun p hp => (hU p hp).1.ne_zero),← he]
    exact (B.monic Z hz).2
  obtain ⟨hm,hi,hl,hu⟩ := hU P hp
  have hpz : P ∣ Z := he.symm ▸ dvd_prod_of_mem (fun p => p) hp
  exact ⟨hm,hi,hl,hu,hi.coprime_iff_not_dvd.mp ((B.sep Z hz).2.of_isCoprime_of_dvd_left hpz),
    hpz.trans hd⟩

theorem Band.unit (B : Band n r t D T) (hz : Z ∈ T) (hp : Irreducible p)
    (hpr : p.natDegree = r) (hq : q ≠ 0) (hqd : q.natDegree ≤ 6*(r/1000))
    (hr : 100 ≤ r) : IsCoprime Z (p*q) := by
  obtain ⟨U,he,hU⟩ := B.factors Z hz
  rw [he]
  refine IsCoprime.prod_left fun P hP => ?_
  obtain ⟨_,hi,hl,hu⟩ := hU P hP
  exact (resSmall_irreducible hi.ne_zero hp (by omega)).symm.mul_right
    (resSmall_irreducible hq hi (by omega))

theorem Band.dvd_card (B : Band n r t D T) (hr : 100 ≤ r)
    (hF : F ≠ 0) (hd : F.natDegree ≤ 3*n) :
    (T.filter fun Z => Z ∣ F).card ≤ 2^(40*n/r) := by
  choose! U he hU using B.factors
  let P := T.biUnion U
  have hP (Q : R3) (hQ : Q ∈ P) : Q.Monic ∧ Irreducible Q ∧ r/10 ≤ Q.natDegree := by
    obtain ⟨Z,hz,h⟩ := mem_biUnion.mp hQ
    obtain ⟨hm,hi,hl,_⟩ := hU Z hz Q h
    exact ⟨hm,hi,by omega⟩
  have hs : T ⊆ bandProducts P := by
    intro Z hz
    exact mem_image.mpr ⟨U Z,mem_powerset.mpr (fun Q hQ => mem_biUnion.mpr ⟨Z,hz,hQ⟩),
      (he Z hz).symm⟩
  refine (card_le_card (filter_subset_filter _ hs)).trans
    ((bandProducts_dvd_card (by omega : 0 < r/10) hF hP).trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
  have hh := Nat.mul_le_mul_left (F.natDegree/(r/10)) (by omega : r ≤ 11*(r/10))
  rw [mul_left_comm] at hh
  have := Nat.div_mul_le_self F.natDegree (r/10)
  omega


theorem fee_le_cost (n r : ℕ) : fee n r ≤ cost n r :=
  Nat.pow_le_pow_right (poolPrice_pos n) ((Nat.div_le_div_right (by omega : 10*n ≤ 100*n)).trans
    (Nat.le_add_right _ _))

theorem Params.low_count (H : Params n x N r m t u) (B : Band n r t D T)
    {j : ℕ} (hj : j = resLength r m (r/1000))
    (χ : AddChar (V3 N) ℂ) (q : R3) (hp : p ≠ 0) (hpr : p.natDegree = r) :
    (∑ Z ∈ T, (resBox Z 1 p q j χ).card) * 3^(2*r) ≤ T.card := by
  let l := r+t+(2*t-j)
  have hr := H.hr
  have hl := H.length
  have ht := H.short
  have hn := H.total
  have hu := H.small
  have hm := H.shift
  have hm' := H.round
  unfold resLength at hj
  have hdiv : Sparse.DivCap l (3^u) :=
    fun F hf hd k => H.div F hf (hd.trans (by unfold l; omega)) k
  have hc := res_count T (q := q) (j := j) χ hp hpr B.monic rfl hdiv
  apply (Nat.mul_le_mul_right (3^(2*r)) hc).trans
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 3^u)).mp
  calc
    _ ≤ 3^t := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ ≤ _ := B.supply.trans (Nat.mul_le_mul_right _ ((fee_le_cost n r).trans H.price))

theorem Band.pair_card (B : Band n r t D T) :
    (poolPairs T {1}).card = T.card := by
  rw [poolPairs_card (fun Z hz => (B.monic Z hz).1)
    (fun Y hy => (mem_singleton.mp hy).symm ▸ monic_one),card_singleton,mul_one]

theorem Band.dual_sum (B : Band n r t D T) (hr : 100 ≤ r)
    (hp : Irreducible p) (hpr : p.natDegree = r)
    (hq : q ≠ 0) (hqd : q.natDegree ≤ 6*(r/1000))
    {j : ℕ} (hrj : r ≤ j) (hj : j+3*q.natDegree ≤ N)
    (a : R3) (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    ∃ U : R3 → R3, (∀ Z ∈ T, Z^2 ∣ D*q^3*U Z - (D*X^N+a)) ∧
      (∑ z ∈ poolPairs T {1}, dualRemainder p D 1 a 0 z χ) =
        ∑ Z ∈ T, ∑ b ∈ resBox Z 1 p q j χ, phase Z (U Z) b := by
  have rep (Z : R3) (hz : Z ∈ T) :=
    dual (B.monic Z hz).1 (B.sep Z hz).1 (B.sep Z hz).2 (B.unit hz hp hpr hq hqd hr)
      a χ (hpr.trans_le hrj) hj hχ
  choose! U hu he using rep
  let R (Z _Y : R3) := ∑ b ∈ resBox Z 1 p q j χ, phase Z (U Z) b
  have hsum := poolPairs_sum (I := T) (J := {1}) (fun Z hz => (B.monic Z hz).1)
    (fun Y hy => (mem_singleton.mp hy).symm ▸ monic_one) R
  simp only [sum_singleton] at hsum
  refine ⟨U,hu,Eq.trans ?_ hsum⟩
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hz',hy⟩ := poolPairs_mem.mp hz
  have he' : z.2 = (⟨1,monic_one⟩ : {p : R3 // p.Monic}) := Subtype.ext (mem_singleton.mp hy)
  have he'' : z = (⟨z.1.val,(B.monic _ hz').1⟩,⟨1,monic_one⟩) := Prod.ext rfl he'
  exact (congrArg (fun w => dualRemainder p D 1 a 0 w χ) he'').trans (he z.1.val hz')

theorem Params.dual_bound (H : Params n x N r m t u) (B : Band n r t D T)
    (hp : Irreducible p) (hpr : p.natDegree = r) (a : R3) (χ : AddChar (V3 N) ℂ)
    (hq : q ≠ 0) (hqd : q.natDegree ≤ 6*(r/1000))
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < dualLength r m (r/1000) ∧ x.val = q*v) → χ x = 1) :
    ‖∑ z ∈ poolPairs T {1}, dualRemainder p D 1 a 0 z χ‖ * 3^(2*r) ≤ T.card := by
  have hr := H.hr
  have hr' : 100 ≤ r := by omega
  have hm := H.round
  have hl := H.length
  have hm' := H.shift
  let j := resLength r m (r/1000)
  obtain ⟨U,_,he⟩ := B.dual_sum hr' hp hpr hq hqd
    (by unfold j resLength; omega : r ≤ j) (by unfold j resLength; omega)
    a χ (resLength_annihilator hr' rfl hqd χ hχ)
  rw [he]
  have hb : ‖∑ Z ∈ T, ∑ b ∈ resBox Z 1 p q j χ, phase Z (U Z) b‖ ≤
      ∑ Z ∈ T, ((resBox Z 1 p q j χ).card : ℝ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun Z _ => (norm_sum_le _ _).trans ?_)
    simp [phase_norm]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 3^(2*r))).trans ?_
  exact_mod_cast H.low_count B (j := j) rfl χ q hp.ne_zero hpr

end Chowla05.Single
