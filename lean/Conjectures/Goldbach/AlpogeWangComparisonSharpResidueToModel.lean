import Mathlib
open Finset ArithmeticFunction
private theorem localDiv : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    let weight := fun (R d : ℕ) =>
      (d : ℂ)*(ArithmeticFunction.moebius d : ℂ)/(d.totient : ℂ) *
        ∑ m ∈ (Finset.Icc 1 (R/d)).filter (Nat.Coprime · d),
          (ArithmeticFunction.moebius m : ℂ)^2/(m.totient : ℂ)
    ∀ (R n : ℕ),
      g R n = ∑ d ∈ (Finset.Icc 1 R).filter (fun d => d ∣ n), weight R d) := by
  classical
  intro e c g u weight R n
  let D := (Icc 1 R).filter (fun d => d ∣ n)
  let F := fun (r d:ℕ) => (moebius r:ℂ) * ((d:ℂ)*(moebius (r/d):ℂ))/(r.totient:ℂ)
  have coeff (r:ℕ) (hr:r ∈ Icc 1 R) :
      (moebius r:ℂ)*c r (n:ℤ)/(r.totient:ℂ) = ∑ d ∈ D, if d ∣ r then F r d else 0 := by
    have rpos := (mem_Icc.mp hr).1
    have rne : r ≠ 0 := by omega
    have same : (r.gcd n).divisors = D.filter (· ∣ r) := by
      ext d
      simp only [D,mem_filter,mem_Icc,Nat.mem_divisors,Nat.gcd_ne_zero_left rne,ne_eq,not_false_eq_true,and_true]
      constructor
      · intro h
        have dr := h.trans (Nat.gcd_dvd_left r n)
        have dp := Nat.pos_of_dvd_of_pos dr rpos
        exact ⟨⟨⟨dp,(Nat.le_of_dvd rpos dr).trans (mem_Icc.mp hr).2⟩,h.trans (Nat.gcd_dvd_right ..)⟩,dr⟩
      · rintro ⟨⟨_,dn⟩,dr⟩
        exact Nat.dvd_gcd dr dn
    change (moebius r:ℂ)*(∑ d ∈ (r.gcd n).divisors,(d:ℂ)*(moebius (r/d):ℂ))/(r.totient:ℂ) = _
    rw [same,mul_sum,sum_div,←sum_filter]
  change (∑ r ∈ Icc 1 R, (moebius r:ℂ)*c r (n:ℤ)/(r.totient:ℂ)) = ∑ d ∈ D,weight R d
  rw [sum_congr rfl coeff,sum_comm]
  apply sum_congr rfl
  intro d hd
  have dp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have reindex : (∑ r ∈ (Icc 1 R).filter (d ∣ ·), F r d) = ∑ m ∈ Icc 1 (R/d), F (d*m) d := by
    apply Eq.symm
    refine sum_nbij (fun m => d*m) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      obtain ⟨lo,hi⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos dp lo,by simpa [mul_comm] using (Nat.le_div_iff_mul_le dp).mp hi⟩,dvd_mul_right ..⟩
    · intro m hm l hl hml
      exact Nat.eq_of_mul_eq_mul_left dp hml
    · intro r hr
      obtain ⟨hI,dv⟩ := mem_filter.mp (mem_coe.mp hr)
      have rpos := (mem_Icc.mp hI).1
      refine ⟨r/d,?_,Nat.mul_div_cancel' dv⟩
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd rpos dv) dp,Nat.div_le_div_right (mem_Icc.mp hI).2⟩
  rw [←sum_filter,reindex]
  dsimp only [weight]
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro m hm
  dsimp only [F]
  rw [Nat.mul_div_cancel_left _ dp]
  by_cases h:m.Coprime d
  · rw [if_pos h,isMultiplicative_moebius.map_mul_of_coprime h.symm,Nat.totient_mul h.symm]
    push_cast; ring
  · rw [if_neg h,moebius_eq_zero_of_not_squarefree (fun sf => h (Nat.squarefree_mul_iff.mp sf).1.symm)]
    simp

open Finset
private theorem intAbelBound (N : ℕ) (a f : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hpre : ∀ i : ℤ, 1 ≤ i → i ≤ N → ‖∑ j ∈ Finset.Icc 1 i, a j‖ ≤ M) :
    ‖∑ j ∈ Finset.Icc (1 : ℤ) N, f j*a j‖ ≤
      (‖f N‖+∑ j ∈ Finset.Ico (1 : ℤ) N, ‖f (j+1)-f j‖)*M := by
  classical
  let J := fun i : ℕ => Finset.Icc (1 : ℤ) i
  let L := fun i : ℕ => Finset.Ico (1 : ℤ) i
  let S := fun i : ℤ => ∑ j ∈ Finset.Icc 1 i,a j
  have step (i : ℕ) : (∑ j ∈ J i,f j*a j) = f i*S i - ∑ j ∈ L i,(f (j+1)-f j)*S j := by
    induction i with
    | zero => simp [J,L,S]
    | succ i ih =>
      by_cases h : i=0
      · subst i; simp [J,L,S]
      have eqJ : J (i+1) = insert ((i:ℤ)+1) (J i) := by ext x; simp [J]; omega
      have eqL : L (i+1) = insert (i:ℤ) (L i) := by ext x; simp [L]; omega
      have nJ : (i:ℤ)+1 ∉ J i := by simp [J]
      have nL : (i:ℤ) ∉ L i := by simp [L]
      have seq : S ((i:ℤ)+1) = a ((i:ℤ)+1)+S i := by
        change (∑ j ∈ J (i+1),a j) = _ 
        rw [eqJ,sum_insert nJ]
      rw [eqJ,eqL,sum_insert nJ,sum_insert nL,ih,Nat.cast_succ,seq]
      ring
  rw [step N]
  have hN : ‖S N‖ ≤ M := by
    by_cases hn : N=0
    · simpa [S,hn] using hM
    · exact hpre N (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) le_rfl
  calc
    _ ≤ ‖f N*S N‖+‖∑ j ∈ L N,(f (j+1)-f j)*S j‖ := norm_sub_le ..
    _ ≤ ‖f N‖*M+∑ j ∈ L N,‖f (j+1)-f j‖*M := by
      apply add_le_add
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)
      · refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpre j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le) (norm_nonneg _)
    _ = _ := by rw [←sum_mul,add_mul]

theorem Conjectures.Goldbach.AlpogeWangComparisonSharpResidueToModel : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    let weight := fun (R d : ℕ) =>
      (d : ℂ)*(ArithmeticFunction.moebius d : ℂ)/(d.totient : ℂ) *
        ∑ m ∈ (Finset.Icc 1 (R/d)).filter (Nat.Coprime · d),
          (ArithmeticFunction.moebius m : ℂ)^2/(m.totient : ℂ)
    let singular := fun (R n : ℕ) =>
      ∑ d ∈ (Finset.Icc 1 R).filter (Nat.Coprime · n),
        weight R d / (d.totient : ℂ)
    ∀ (X R n : ℕ) (shift : Bool) (W f : ℤ → ℂ) (μ : ℂ) (Emean Eclass : ℝ),
      0 < R → 0 < X → 0 ≤ Emean → 0 ≤ Eclass →
      (∀ u ∈ Finset.Icc (1 : ℤ) X, W u ≠ 0 →
        ∀ d ∈ Finset.Icc 1 R, u.natAbs.Coprime d) →
      (∀ l u : ℤ, 1 ≤ l → l ≤ u → u ≤ X →
        ‖∑ j ∈ Finset.Icc l u, (W j - μ)‖ ≤ Emean) →
      (∀ d ∈ Finset.Icc 1 R, ∀ r : ℤ, r.natAbs.Coprime d →
        ∀ l u : ℤ, 1 ≤ l → l ≤ u → u ≤ X →
        ‖(∑ j ∈ (Finset.Icc l u).filter (fun j => (d : ℤ) ∣ j-r), W j) -
            (∑ j ∈ Finset.Icc l u, W j)/(d.totient : ℂ)‖ ≤ Eclass) →
      let v := fun (u : ℤ) => if shift then u+(n : ℤ) else (n : ℤ)-u
      let V := ‖f X‖ + ∑ j ∈ Finset.Ico (1 : ℤ) X, ‖f (j+1)-f j‖
      ‖(∑ u ∈ Finset.Icc (1 : ℤ) X, W u*f u*g R (v u).natAbs) -
         singular R n * μ * (∑ u ∈ Finset.Icc (1 : ℤ) X, f u)‖ ≤
        V * (‖singular R n‖*Emean +
          (∑ d ∈ (Finset.Icc 1 R).filter (Nat.Coprime · n), ‖weight R d‖)*Eclass)) := by
  classical
  intro e c g model weight singular X R n shift W f μ Emean Eclass hR hX hM hC rough mean cls v V
  let D := (Icc 1 R).filter (Nat.Coprime · n)
  let w := weight R
  let σ := singular R n
  let r : ℤ := if shift then -(n:ℤ) else (n:ℤ)
  have hr : r.natAbs = n := by cases shift <;> simp [r]
  have congru (j : ℤ) (d : ℕ) : (d ∣ (v j).natAbs) ↔ (d:ℤ) ∣ j-r := by
    rw [←Int.natCast_dvd]
    cases shift
    · change ((d:ℤ) ∣ (n:ℤ)-j) ↔ (d:ℤ) ∣ j-(n:ℤ)
      rw [←neg_sub j (n:ℤ),Int.dvd_neg]
    · simp [v,r]
  have good (j : ℤ) (hj : j ∈ Icc (1 : ℤ) X) (hw : W j ≠ 0) (d : ℕ) (hd : d ∈ Icc 1 R)
      (hdv : (d:ℤ) ∣ j-r) : d.Coprime n := by
    let b := d.gcd n
    have hbd : b ∣ d := Nat.gcd_dvd_left .. 
    have hbr : (b:ℤ) ∣ r := Int.natCast_dvd.mpr (hr ▸ Nat.gcd_dvd_right d n)
    have hbj : (b:ℤ) ∣ j := by
      have casted : (b:ℤ) ∣ (d:ℤ) := by exact_mod_cast hbd
      simpa only [sub_add_cancel] using dvd_add (casted.trans hdv) hbr
    have hh := Nat.dvd_gcd (Int.natCast_dvd.mp hbj) hbd
    rw [(rough j hj hw d hd).gcd_eq_one] at hh
    exact Nat.dvd_one.mp hh
  have expansion (j : ℤ) (hj : j ∈ Icc (1 : ℤ) X) :
      W j*g R (v j).natAbs = ∑ d ∈ D, w d * (if (d:ℤ) ∣ j-r then W j else 0) := by
    have hdv : g R (v j).natAbs = ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ (v j).natAbs),w d := localDiv ..
    rw [hdv,mul_sum]
    simp only [D,Finset.sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases h : (d:ℤ) ∣ j-r <;> by_cases hw : W j = 0
    · simp [hw]
    · simp [h,(congru j d).mpr h,good j hj hw d hd h,w,mul_comm]
    · simp [hw]
    · simp [h,mt (congru j d).mp h]
  let z := fun (d : ℕ) (j : ℤ) => (if (d:ℤ) ∣ j-r then W j else 0)-W j/(d.totient:ℂ)
  let A := fun j => W j*g R (v j).natAbs - σ*μ
  have eqσ : σ = ∑ d ∈ D,w d/(d.totient:ℂ) := rfl
  have point (j : ℤ) (hj : j ∈ Icc (1 : ℤ) X) :
      A j = (∑ d ∈ D,w d*z d j)+σ*(W j-μ) := by
    dsimp only [A]
    rw [expansion j hj]
    have hcor : (∑ d ∈ D,w d*(W j/(d.totient:ℂ))) = σ*W j := by
      rw [eqσ,sum_mul]
      apply sum_congr rfl
      intro d _
      ring
    simp only [z,mul_sub,sum_sub_distrib,hcor]
    ring
  let B := ‖σ‖*Emean + (∑ d ∈ D, ‖w d‖)*Eclass
  have hb : 0 ≤ B := add_nonneg (mul_nonneg (norm_nonneg _) hM) (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hC)
  have hp (i : ℤ) (hi : 1 ≤ i) (hix : i ≤ X) : ‖∑ j ∈ Icc 1 i, A j‖ ≤ B := by
    let J := Icc 1 i
    have part (d) (hd : d ∈ D) : ‖∑ j ∈ J,z d j‖ ≤ Eclass := by
      dsimp only [z]
      rw [sum_sub_distrib,←sum_filter,←sum_div]
      exact cls d (mem_filter.mp hd).1 r (hr ▸ (mem_filter.mp hd).2.symm) 1 i le_rfl hi hix
    have iden : (∑ j ∈ J,A j) =
        (∑ d ∈ D,w d*∑ j ∈ J,z d j) + σ*∑ j ∈ J,(W j-μ) := by
      rw [sum_congr rfl (fun j hj => point j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hix⟩))]
      rw [sum_add_distrib,sum_comm]
      simp only [J,mul_sum]
    rw [iden]
    calc
      _ ≤ ‖∑ d ∈ D,w d*∑ j ∈ J,z d j‖ + ‖σ*∑ j ∈ J,(W j-μ)‖ := norm_add_le .. 
      _ ≤ (∑ d ∈ D, ‖w d‖*Eclass)+‖σ‖*Emean := by
        apply add_le_add
        · refine (norm_sum_le ..).trans (sum_le_sum fun d hd => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (part d hd) (norm_nonneg _)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (mean 1 i le_rfl hi hix) (norm_nonneg _)
      _ = B := by rw [←sum_mul,add_comm]
  have ab := intAbelBound X A f B hb hp
  have total : (∑ j ∈ Icc (1:ℤ) X,W j*f j*g R (v j).natAbs) - σ*μ*(∑ j ∈ Icc (1:ℤ) X,f j) =
      ∑ j ∈ Icc (1:ℤ) X,f j*A j := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only [A]
    ring
  change ‖_ - σ*μ*_‖ ≤ _
  rw [total]
  exact ab

