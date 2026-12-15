import Conjectures.Goldbach.FfsumGap.GapBrun

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part53HayesUnits Part63
open scoped Classical
noncomputable section
variable [Lag] {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
abbrev Profile (K : Type*) [Field K] [Lag] := Jet K gapN
set_option maxHeartbeats 4000000 in
abbrev prof (F : K[X]) := jet gapN F

set_option maxHeartbeats 4000000 in
lemma prof_mul {F G : K[X]} (hf : F.Monic) (hg : G.Monic) :
    prof (F*G) = prof F * prof G := jet_mul _ hf hg

set_option maxHeartbeats 4000000 in
lemma prof_X (a : ℕ) : prof (X^a : K[X]) = 1 := by
  have hx := jet_mul gapN (monic_X_pow (R:=K) gapN) (monic_X_pow a)
  apply mul_left_cancel (a:=prof (X^gapN : K[X]))
  rw [mul_one,← hx,←pow_add]
  apply (wildTopEquiv K gapN).injective
  funext i
  rw [jet_coeff (monic_X_pow _) (natDegree_X_pow _) (by omega),
    jet_coeff (monic_X_pow _) (natDegree_X_pow _) (by omega),coeff_X_pow,coeff_X_pow,
    if_neg (by have := gap_pos; omega),if_neg (by have := gap_pos; omega)]

set_option maxHeartbeats 4000000 in
def bump (K : Type*) [Field K] [Lag] : Profile K := prof (X^gapN + 1 : K[X])

set_option maxHeartbeats 4000000 in
lemma prof_bump {F : K[X]} {n : ℕ} (fm : F.Monic) (fd : F.natDegree=n)
    (hg : gapN ≤ n) :
    prof (F + X^(n-gapN)) = prof F * bump K := by
  have gp := gap_pos
  obtain ⟨xm,xd⟩ := monic_add_lt (monic_X_pow (R:=K) gapN) (natDegree_X_pow _)
    (show (1:K[X]).degree < (gapN:WithBot ℕ) by rw [degree_one]; exact_mod_cast gp)
  obtain ⟨ym,yd⟩ := monic_add_lt fm fd (show (X^(n-gapN):K[X]).degree < (n:WithBot ℕ) by
    rw [degree_X_pow,Nat.cast_lt]; omega)
  unfold bump
  rw [←prof_mul fm xm,←mul_one (prof (F+X^(n-gapN))),←prof_X gapN,←prof_mul ym (monic_X_pow _)]
  apply (jet_eq_iff (ym.mul (monic_X_pow _)) (n:=n+gapN)
    (by rw [ym.natDegree_mul (monic_X_pow _),yd,natDegree_X_pow])
    (fm.mul xm) (by rw [fm.natDegree_mul xm,fd,xd]) (by omega)).mpr
  rw [add_mul,←pow_add,Nat.sub_add_cancel hg,Nat.add_sub_cancel,
    show F*X^gapN+X^n-F*(X^gapN+1) = -(F-X^n) by ring, degree_neg]
  exact low_sub_X fm fd

set_option maxHeartbeats 4000000 in
def seed (t : Profile K) : K[X] :=
  X^gapN + ((degreeLTEquiv K gapN).symm (fun i => wildTopEquiv K gapN t i.rev)).val

set_option maxHeartbeats 4000000 in
lemma seed_spec (t : Profile K) :
    (seed t).Monic ∧ (seed t).natDegree = gapN ∧ prof (seed t) = t := by
  let f := fun i : Fin gapN => wildTopEquiv K gapN t i.rev
  let U := (degreeLTEquiv K gapN).symm f
  obtain ⟨hm,hd⟩ := monic_add_lt (monic_X_pow (R:=K) gapN) (natDegree_X_pow _)
    (mem_degreeLT.mp U.property)
  refine ⟨hm,hd,?_⟩
  change prof (X^gapN + U.val) = t
  apply (wildTopEquiv K gapN).injective
  funext i
  rw [jet_coeff hm hd le_rfl,coeff_add,coeff_X_pow,if_neg (by have := gap_pos; omega),zero_add]
  have z : (degreeLTEquiv K gapN) U = f := LinearEquiv.apply_symm_apply _ _
  have ez : U.val.coeff i.rev.val = f i.rev := congrFun z i.rev
  rw [show gapN-(i.val+1) = i.rev.val by simp [Fin.val_rev],ez]
  simp [f]

set_option maxHeartbeats 4000000 in
def axisTwoTop (a : ℕ) (t : Profile K) : K[X] := seed t * X^a

set_option maxHeartbeats 4000000 in
lemma axisTwo_top_spec (a : ℕ) (t : Profile K) :
    (axisTwoTop a t).Monic ∧ (axisTwoTop a t).natDegree = a+gapN ∧
      prof (axisTwoTop a t) = t := by
  obtain ⟨hm,hd,ht⟩ := seed_spec t
  unfold axisTwoTop
  refine ⟨hm.mul (monic_X_pow _),?_,?_⟩
  · rw [hm.natDegree_mul (monic_X_pow _),hd,natDegree_X_pow,add_comm]
  · rw [prof_mul hm (monic_X_pow _),ht,prof_X,mul_one]

set_option maxHeartbeats 4000000 in
lemma axisTwo_top_bump (a : ℕ) (t : Profile K) :
    axisTwoTop a (t*bump K) = axisTwoTop a t + X^a := by
  obtain ⟨hm,hd,ht⟩ := seed_spec t
  obtain ⟨hm',hd',ht'⟩ := seed_spec (t*bump K)
  have he := prof_bump hm hd le_rfl
  rw [tsub_self,pow_zero,ht,←ht'] at he
  obtain ⟨ym,yd⟩ := monic_add_lt hm hd (show (1:K[X]).degree < (gapN:WithBot ℕ) by
    rw [degree_one]; exact_mod_cast gap_pos)
  have low := (jet_eq_iff ym yd hm' hd' le_rfl).mp he
  rw [tsub_self,degree_lt_iff_coeff_zero] at low
  have E : seed t + 1 = seed (t * bump K) := sub_eq_zero.mp (by
    ext i; rw [coeff_zero]; exact low i (Nat.zero_le _))
  rw [axisTwoTop,←E,add_mul,one_mul,axisTwoTop]

set_option maxHeartbeats 4000000 in
lemma axisTwo_add_low_monic {F Z : K[X]} {b : ℕ} (fm : F.Monic) (fd : F.natDegree=b)
    (hb : gapN≤b) (hz : Z.degree < ((b-gapN : ℕ) : WithBot ℕ)) :
    (Z+F).Monic ∧ (Z+F).natDegree=b ∧ prof (Z+F)=prof F := by
  rw [add_comm]
  obtain ⟨m,d⟩ := monic_add_lt fm fd (hz.trans_le (by exact_mod_cast Nat.sub_le b gapN))
  refine ⟨m,d,(jet_eq_iff m d fm fd hb).mpr ?_⟩
  rwa [add_sub_cancel_left]

set_option maxHeartbeats 4000000 in
lemma axisTwo_top_add_low {a : ℕ} (t : Profile K) {Z : K[X]} (hz : Z.degree < a) :
    (axisTwoTop a t+Z).Monic ∧ (axisTwoTop a t+Z).natDegree=a+gapN ∧
      prof (axisTwoTop a t+Z)=t := by
  obtain ⟨m,d,h⟩ := axisTwo_top_spec a t
  rw [add_comm]
  obtain ⟨m',d',e⟩ := axisTwo_add_low_monic m d (by omega) (Z:=Z) (by rwa [Nat.add_sub_cancel])
  exact ⟨m',d',e.trans h⟩

set_option maxHeartbeats 4000000 in
lemma axisTwo_top_exact {a : ℕ} (t : Profile K) {Y : K[X]} (ym : Y.Monic)
    (yd : Y.natDegree=a+gapN) (yt : prof Y=t) :
    ∃ Z : degreeLT K a, Y = axisTwoTop a t + Z.val := by
  obtain ⟨m,d,h⟩ := axisTwo_top_spec a t
  have e := (jet_eq_iff ym yd m d (by omega)).mp (yt.trans h.symm)
  rw [Nat.add_sub_cancel] at e
  exact ⟨⟨Y-axisTwoTop a t,mem_degreeLT.mpr e⟩,(add_sub_cancel ..).symm⟩

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
lemma axisTwo_add_profile {P H : K[X]} {a : ℕ}
    (pm : P.Monic) (hm : H.Monic) (pd : P.natDegree=a+gapN) (hd : H.natDegree=a+gapN) :
    prof P = prof H * bump K ↔ (P+H).Monic ∧ (P+H).natDegree=a := by
  have r := requested_iff gap_pos (show gapN ≤ a+gapN by omega) hm hd pm pd
  rw [show requested gapN (a+gapN) H = prof H * bump K from prof_bump hm hd (by omega),
    CharTwo.sub_eq_add,Nat.add_sub_cancel] at r
  exact r

set_option maxHeartbeats 4000000 in
lemma axisTwo_adjusted_shift_low {D M H : K[X]} {n d e a : ℕ}
    (dm : D.Monic) (mm : M.Monic) (hm : H.Monic)
    (dd : D.natDegree=d) (md : M.natDegree=e) (hd : H.natDegree=n)
    (hdeg : e+d+a+gapN=n) :
    (H+(M*D)*axisTwoTop a (prof H / prof M / prof D)).degree < ((n-gapN:ℕ):WithBot ℕ) := by
  obtain ⟨lm,ld,ltc⟩ := axisTwo_top_spec a (prof H / prof M / prof D)
  rw [←CharTwo.sub_eq_add,←jet_eq_iff hm hd ((mm.mul dm).mul lm)
    (by rw [(mm.mul dm).natDegree_mul lm,mm.natDegree_mul dm,md,dd,ld]; omega) (by omega)]
  change prof H = prof _
  rw [prof_mul (mm.mul dm) lm,prof_mul mm dm,ltc]
  rw [mul_assoc,mul_div_cancel,mul_div_cancel]

variable [Fintype K]

set_option maxHeartbeats 4000000 in
noncomputable instance fintypeProfile (L : Type*) [Field L] [Fintype L] [Lag] : Fintype (Profile L) :=
  Fintype.ofEquiv (Fin gapN → L) (wildTopEquiv L gapN).symm

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
lemma card_profile : Fintype.card (Profile K) = qK K ^ gapN := by
  rw [Fintype.card_congr (α:=Profile K) (wildTopEquiv K gapN),Fintype.card_fun,Fintype.card_fin]
  rfl

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance AxisTwoAlgebrafintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisTwoAlgebrafintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

export SuperPolyChar2.Part64 (axisTwo_gate_iff axisTwoBStar axisTwo_B_star_spec axisTwo_B_congruence)

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
theorem axisTwo_trace_mul_square {s Q : K[X]} (sm : s.Monic) (qm : Q.Monic) :
    prof (s^2*Q) = prof s ^ 2 * prof Q := by
  rw [pow_two,prof_mul (sm.mul sm) qm,prof_mul sm sm,pow_two]

set_option maxHeartbeats 4000000 in
def axisTwoSourceSum (n : ℕ) (H : K[X]) (d e : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) : ℂ :=
    ∑ M : MonicDegK K e, β M.val *
      ∑ D : MonicDegK K d, ∑ B : MonicDegK K (n-e),
        if IsCoprime M.val D.val ∧ IsCoprime (D.val*M.val) H ∧
          IsCoprime B.val H ∧ D.val∣M.val*B.val+H ∧
          prof (M.val*B.val)=prof H * bump K then
            let A := (M.val*B.val+H)/ₘ D.val
            α B.val * (muK A:ℂ) * tag D.val A
        else 0


set_option maxHeartbeats 4000000 in
def axisTwoB (D b : K[X]) (a : ℕ) (t : Profile K) (Z : K[X]) : K[X] :=
  b+D*(axisTwoTop a t+Z)

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
theorem axisTwo_B_independent {s H Q₀ Q₁ D : K[X]} (dm : D.Monic)
    (hcop : IsCoprime (s^2*Q₀) D) (hc : D ∣ Q₀-Q₁)
    (ht : prof Q₀=prof Q₁)
    (a : ℕ) (Z : K[X]) :
    axisTwoB D (axisTwoBStar (s^2*Q₀) H D) a
        (prof H / (prof s ^ 2 * prof Q₀) / prof D * bump K) Z =
      axisTwoB D (axisTwoBStar (s^2*Q₁) H D) a
        (prof H / (prof s ^ 2 * prof Q₁) / prof D * bump K) Z := by
  have hc' : D∣s^2*Q₀-s^2*Q₁ := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right hc _
  obtain ⟨_,hB⟩ := compact_axis_lift_congr dm hcop hc' H
  unfold axisTwoBStar
  rw [hB,ht]

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance AxisTwoClassesfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisTwoClassesfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def axisTwoClass {d : ℕ} (D : MonicDegK K d) (u : degreeLT K d) (t : Profile K) (b : ℕ) :
    Finset (MonicDegK K b) :=
  (compactQClass D u b).filter (fun Q => prof Q.val=t)

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
theorem axisTwo_profile_from_box {d b : ℕ} (db : d+gapN ≤ b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : Profile K) (Z : degreeLT K (b-d-gapN)) :
    let Y := axisTwoTop (b-d-gapN) (t/prof D.val)+Z.val
    let Q := u.val+D.val*Y
    Q.Monic ∧ Q.natDegree=b ∧ prof Q=t := by
  intro Y Q
  have ⟨ym,yd,yt⟩ := axisTwo_top_add_low (t/prof D.val) (mem_degreeLT.mp Z.property)
  have ym' : Y.Monic := ym
  have yd' : Y.natDegree=b-d := by change Y.natDegree=b-d-gapN+gapN at yd; omega
  have ft : prof (D.val*Y)=t := by
    rw [prof_mul D.property.1 ym',show prof Y=t/prof D.val from yt]
    rw [mul_div_cancel]
  have Fm := D.property.1.mul ym'
  have Fd : (D.val*Y).natDegree=b := by
    rw [D.property.1.natDegree_mul ym',D.property.2,yd']
    omega
  have hsmall : u.val.degree < ((b-gapN:ℕ):WithBot ℕ) :=
    (mem_degreeLT.mp u.property).trans_le (by exact_mod_cast (show d≤b-gapN by omega))
  exact ⟨(axisTwo_add_low_monic Fm Fd (by omega) hsmall).1,
    (axisTwo_add_low_monic Fm Fd (by omega) hsmall).2.1,
      (axisTwo_add_low_monic Fm Fd (by omega) hsmall).2.2.trans ft⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_class_iff {d b : ℕ} (db : d+gapN ≤ b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : Profile K) (Q : MonicDegK K b) :
    Q∈axisTwoClass D u t b ↔ ∃ Z : degreeLT K (b-d-gapN),
      Q.val = u.val+D.val*(axisTwoTop (b-d-gapN) (t/prof D.val)+Z.val) := by
  constructor
  · intro hs
    have ht := (mem_filter.mp hs).2
    have hd := (mem_filter.mp (mem_filter.mp hs).1).2
    obtain ⟨Y,he⟩ := hd
    have hsmall : (-u.val).degree < ((b-gapN:ℕ):WithBot ℕ) := by
      rw [degree_neg]
      exact (mem_degreeLT.mp u.property).trans_le (by exact_mod_cast (show d≤b-gapN by omega))
    obtain ⟨fm,fd,ft⟩ := axisTwo_add_low_monic Q.property.1 Q.property.2 (by omega : gapN ≤ b) hsmall
    have eq : -u.val+Q.val=D.val*Y := by linear_combination he
    rw [eq] at fm fd ft
    have ym := D.property.1.of_mul_monic_left fm
    have yd : Y.natDegree=b-d-gapN+gapN := by
      rw [D.property.1.natDegree_mul ym,D.property.2] at fd
      omega
    have yt : prof Y=t/prof D.val := by
      rw [prof_mul D.property.1 ym,ht] at ft
      rw [←ft,mul_div_cancel_left]
    obtain ⟨Z,hZ⟩ := axisTwo_top_exact (t/prof D.val) ym yd yt
    refine ⟨Z,?_⟩
    exact (show Q.val=u.val+D.val*Y by linear_combination he).trans (by rw [hZ])
  · rintro ⟨Z,hZ⟩
    have ht := (axisTwo_profile_from_box db D u t Z).2.2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [hZ,add_sub_cancel_left]
      exact dvd_mul_right ..
    · rw [hZ]
      exact ht

set_option maxHeartbeats 4000000 in
theorem axisTwo_class_card {d b : ℕ} (db : d+gapN ≤ b)
    (D : MonicDegK K d) (u : degreeLT K d) (t : Profile K) :
    (axisTwoClass D u t b).card=qK K^(b-d-gapN) := by
  let a := b-d-gapN
  let f (Z : degreeLT K a) : MonicDegK K b :=
    ⟨u.val+D.val*(axisTwoTop a (t/prof D.val)+Z.val),
      (axisTwo_profile_from_box db D u t Z).1,(axisTwo_profile_from_box db D u t Z).2.1⟩
  rw [← card_degreeLTK (K:=K) a,← card_univ]
  symm
  refine card_bij (fun Z _=>f Z) ?_ ?_ ?_
  · intro Z _
    exact (axisTwo_class_iff db D u t (f Z)).mpr ⟨Z,rfl⟩
  · intro Z _ Z' _ h
    have e := congrArg (fun A : MonicDegK K b => A.val) h
    change u.val+D.val*(axisTwoTop a (t/prof D.val)+Z.val)=
      u.val+D.val*(axisTwoTop a (t/prof D.val)+Z'.val) at e
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ D.property.1.ne_zero (add_left_cancel e)))
  · intro Q hQ
    obtain ⟨Z,hZ⟩ := (axisTwo_class_iff db D u t Q).mp hQ
    exact ⟨Z,mem_univ _,Subtype.ext hZ.symm⟩

omit [CharP K 2] in

theorem axisTwo_class_sum {V : Type*} [AddCommMonoid V] {d b : ℕ}
    (D : MonicDegK K d) (f : MonicDegK K b → V) :
    (∑ u : degreeLT K d,∑ t : Profile K,∑ Q∈axisTwoClass D u t b,f Q) = ∑ Q,f Q := by
  rw [←compact_Q_class_sum D f]
  apply sum_congr rfl
  intro u _
  exact sum_fiberwise_of_maps_to (fun (Q : MonicDegK K b) (_ : Q∈compactQClass D u b) =>
    mem_univ (prof Q.val)) f

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_B_class {n d e a : ℕ} {M H : K[X]}
    (D : MonicDegK K d) (mm : M.Monic) (co : IsCoprime M D.val)
    (room : e+d+a+gapN=n) (B : MonicDegK K (n-e)) :
    (D.val∣M*B.val+H ∧ prof (M*B.val)=prof H * bump K) ↔
      ∃ Z : degreeLT K a, B.val=axisTwoB D.val (axisTwoBStar M H D.val) a
        (prof H / prof M / prof D.val * bump K) Z.val := by
  have deg : d+gapN≤n-e := by omega
  have da : n-e-d-gapN=a := by omega
  let c : degreeLT K d := ⟨axisTwoBStar M H D.val,by
    have h := (axisTwo_B_star_spec (H:=H) D.property.1 co).1
    apply mem_degreeLT.mpr
    rwa [degree_eq_natDegree D.property.1.ne_zero,D.property.2] at h⟩
  let t := prof H * bump K / prof M
  have ht : prof (M*B.val)=prof H * bump K ↔ prof B.val=t := by
    rw [prof_mul mm B.property.1]
    unfold t
    exact ⟨fun h => by rw [←h,mul_div_cancel_left], fun h => by rw [h,mul_div_cancel]⟩
  have e : t/prof D.val=prof H / prof M / prof D.val * bump K := by
    simp only [t,div_eq_mul_inv]
    ac_rfl
  rw [axisTwo_B_congruence D.property.1 co,ht]
  have cl := axisTwo_class_iff deg D c t B
  unfold axisTwoClass compactQClass at cl
  simp only [mem_filter,mem_univ,true_and] at cl
  rw [cl,da,e]
  rfl

end
end SuperPolyChar2.Gap
