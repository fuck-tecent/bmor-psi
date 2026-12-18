import Conjectures.Goldbach.AlreadRationalRadical.OrderedCoordinateCounts

/-! 按支撑条件拆分多项式的单项式和，将分层取值与维特坐标联系起来。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M67784 -/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [CommRing K]
  {ω ω':ι → ℝ} {γ γ':ℝ} {Q R:psIdl K dep}
/-- 推出Q∈smDep p dep K ω γ' -/
theorem qMemDep2 (hω: ∀ l, ω l ≤ ω' l) (hγ:γ ≤ γ') (h:Q ∈ smDep p dep K ω' γ):Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => ((suppLeSumLe hω a).trans (depIffSupp.1 h a ha)).trans hγ
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep p dep K ω γ -/
theorem qDep (h:Q ∈ smDep2 p dep K ω γ):Q ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => (depIffSupp2.1 h a ha).le
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep7 p dep K ω γ' -/
theorem qDep2 (hγ:γ' < γ) (h:Q ∈ smDep3 p dep K ω γ):Q ∈ smDep7 p dep K ω γ' :=
  depIffSupp5.2 fun a ha => hγ.trans_le (depIffSupp3.1 h a ha)
omit [Fact p.Prime] in
/-- 环化简，将idlEqP化为积 -/
theorem mul103 (τ:ℝ) (a:ProjH dep):idlEqP p (fun _ => τ) a = τ*idlEqP p 1 a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring
variable [DecidableEq ι]
/-- 分类得0≤valLtOne2 T l -/
theorem valNonneg21 (T:Finset ι) (l:ι):0 ≤ valLtOne2 T l := by
  unfold valLtOne2; split_ifs <;> norm_num
/-- 逐点证valLtOne2为一 -/
theorem univEqOne [Fintype ι]:valLtOne2 (Finset.univ:Finset ι) = 1 := by
  funext l; simp [valLtOne2]
omit [Fact p.Prime] in
/-- 将Finsupp.weight化为权重 -/
private theorem finsupp2 (n:ℕ) (T:Finset ι) (a:ProjH dep) :
    Finsupp.weight (fun v => (dep3 p n T v:ℤ)) a = (Finsupp.weight (dep3 p n T) a:ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
omit [Fact p.Prime] in
/-- 将Finsupp.weight化为相反数 -/
private theorem finsupp16 (n:ℕ) (T:Finset ι) (a:ProjH dep) :
    Finsupp.weight (fun v => -(dep3 p n T v:ℤ)) a = -(Finsupp.weight (dep3 p n T) a:ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
/-- 转换数域证Q属于smDep -/
theorem qDep4 {n:ℕ} (hn: ∀ l, dep l ≤ n) {T:Finset ι} {k:ℤ} (h:Q ∈ (dep4 p dep K n T).F k) :
    Q ∈ smDep p dep K (valLtOne2 T) (k*p/(p:ℝ)^n) := depIffSupp.2 fun a ha => by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [finsupp2] at h1
  have h2:((Finsupp.weight (dep3 p n T) a:ℕ):ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← finsuppEqPow hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le
/-- 改写证algIndepEqZero属于smDep3 -/
theorem depDep7 {n:ℕ} (hn: ∀ l, dep l ≤ n) {T:Finset ι} {y:Pt p ι K} {k:ℤ}
    (h:Q ∈ (dep10 dep K n T y).F (-k)) :
    algIndepEqZero dep K y Q ∈ smDep3 p dep K (valLtOne2 T) (k*p/(p:ℝ)^n) := depIffSupp3.2 fun a ha => by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [finsupp16, neg_le_neg_iff] at h1
  have h2:(k:ℝ) ≤ ((Finsupp.weight (dep3 p n T) a:ℕ):ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← finsuppEqPow hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le
section point
variable {d m:ℕ}
end point
end APF.PPM.WCP.SuppWt
end
end

/- P.M21694 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 由v和h₁构造elimInr61 -/
private def elimInr61 (r m:ℕ) :
    ({v:inrE (depA r (m+1)) | v.1.2 = 0}ᶜ:Set (inrE (depA r (m+1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2-1, by
    have h₁ := v.1.2
    have h₂:v.1.1.2 ≠ 0 := v.2
    simp only [depA] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1+1), by simp [depA]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hvAux⟩ := v
    have h₂:j ≠ 0 := hvAux
    apply Subtype.ext
    apply Subtype.ext
    show (l, j-1+1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp
/-- 把基数化为积 -/
private theorem elimInrEqMul (r m:ℕ) :
    ({v:inrE (depA r (m+1)) | v.1.2 = 0}ᶜ:Set (inrE (depA r (m+1)))).ncard = r*m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (elimInr61 r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]
/-- 验证条件集满足ElimInrH -/
private theorem elimInr10 (r m:ℕ):ElimInrH {v:inrE (depA r (m+1)) | v.1.2 = 0} := by
  intro v hvAux u _ hu
  simp only [Set.mem_ofPred_eq] at hvAux ⊢
  omega
/-- 用外延性传递ElimInrH条件 -/
private theorem memEqSubtype {r m:ℕ} {S:Set (inrE (depA r (m+1)))} (hS:ElimInrH S) {y:inrE (depA r (m+1))}
    (hy:y.1.2 ≠ 0)
    (hmax: ∀ v ∈ S \ {v:inrE (depA r (m+1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2):ElimInrH (S \ {y}) := by
  intro v hvAux u hu₁ hu₂
  refine ⟨hS v hvAux.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy:v.1.2 ≤ u.1.2 := hmax v ⟨hvAux.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hvAux.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))
/-- 用h推出SuppCond -/
private theorem suppCondId (hdrop:PrIsCl5) (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m:ℕ) (Q:psIdl K (depA r (m+1))) (γ δ e:ℕ) (hγ:Q ∈ smDep p _ K 1 γ) (hδ:0 < δ)
    (hLe_74:δ ≤ γ) (he:γ+1 ≤ e*δ) (hp:(r*m).factorial*e^(r*m) ≤ p) :
    ∀ (n:ℕ) (S:Set (inrE (depA r (m+1)))) (c:ℝ), ElimInrH S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard+n = r*m → SuppCond (idealDep p c Q) S →
      SuppCond (idealDep p (c+2*δ*n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hHdropE
    have hS:S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hHdropE
  | succ n ih =>
    intro S c hS hsub hn hc hHdropE
    classical
    have hfin:(S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hNeA:(S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr hNeA)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0:y.1.2 ≠ 0 := hyT.2
    have hmax': ∀ v ∈ S \ {v:inrE (depA r (m+1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hvAux =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hvAux)
    have he0:0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk:Sᶜ.ncard.factorial*e^(Sᶜ.ncard+1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have hstepA := hdrop p K r m S y Q c γ δ e hS hy0 hγ hδ hLe_74 he hpk hHdropE
    have hcardS := Set.ncard_add_ncard_compl S
    have hCard42 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff:(S \ {y}).ncard = S.ncard-1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hSPos:0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn':((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c+2*δ) (memEqSubtype hS hy0 hmax')
      (fun v hvAux => ⟨hsub hvAux, by rintro rfl; exact hy0 hvAux⟩) hn' (by omega) hstepA
    have hc':c+2*(δ:ℝ)*((n+1:ℕ):ℝ) = c+2*δ+2*δ*n := by
      push_cast
      ring
    rw [hc']
    exact h
/-- 构造PrIsCl2所需见证 -/
theorem hdropHstart:Ar84 := by
  intro hpowA hdrop p _ K _ _ _ r m Q γ δ e hQ hγ hδ hLe_74 he hp
  have hstart:SuppCond (idealDep p 0 Q) (Set.univ:Set (inrE (depA r (m+1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [idlEqP], by rw [depEqOne]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have hHdropE := suppCondId hdrop p K r m Q γ δ e hγ hδ hLe_74 he hp (r*m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, elimInrEqMul]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hdegAux⟩ :=
    hpowA p K r m {v | v.1.2 = 0} Q (0+2*δ*(r*m:ℕ)) γ δ e (elimInr10 r m) hγ hδ hLe_74 he hHdropE
  rw [elimInrEqMul] at hdegAux
  have hc:(0:ℝ)+2*δ*((r*m:ℕ):ℝ)+δ = (2*(r*m)+1)*δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hdegAux⟩
end Arithmetic.WittVan
end
end

/- P.M04806 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 按定义，将card值化为r*n -/
private theorem cardEqDep (r n:ℕ):Fintype.card (inrE (depA r n)) = r*n := by
  let e:inrE (depA r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
/-- 清分母，将weight化为积 -/
private theorem weightEqPowP71 (p:ℕ) [Fact p.Prime] {r m:ℕ} (a:ProjH (depA r (m+1))) :
    (weight (fun v:inrE (depA r (m+1)) => p^v.1.2) a:ℝ) = idlEqP p 1 a*(p:ℝ)^m := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, natBd, Pi.one_apply, one_mul, depA]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 构造PrIsCl9所需见证 -/
theorem evalGtLow:FacMonic5 := by
  intro evalGt traceEqSum low p _ K _ _ _ r m N Q γ hN hp hQ hγ hExpLeN
  have hp0:(0:ℝ) < (p:ℝ)^m := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) m
  have hkeyAux:(r*m).factorial*(N+1)^(r*m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold fac5
    have h1:1 ≤ (r*(m+1)+2)*N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r*m).factorial*(N+1)^(r*m) = 1*((r*m).factorial*(N+1)^(r*m)) := (one_mul _).symm
      _ ≤ (r*(m+1)+2)*N*((r*m).factorial*(N+1)^(r*m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hleA:Q ∈ smDep p _ K 1 (N:ℕ) := depIffSupp.2 fun a ha => (depIffSupp2.1 hγ a ha).le.trans hExpLeN
  obtain ⟨ρ, R, hρ, hR0Aux, hRs, hIdealEqSMon, fac189⟩ :=
    evalGt p K r m Q N 1 (N+1) hQ hleA Nat.one_pos hN (by rw [mul_one]) hkeyAux
  set w:inrE (depA r (m+1)) → ℕ := fun v => p^v.1.2 with hw
  set c:ℕ := N*(r*m).factorial*(N+1)^(r*m)*p^m with hc
  have hIsGtOne:ExpCard w R (c*ρ) := by
    intro a ha
    have h1 := depIffSupp.1 fac189 a ha
    have h2 := weightEqPowP71 p a
    have h3:(weight w a:ℝ) ≤ ((c*ρ:ℕ):ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hG0Aux, hMvPEqZero, hGLeJ, sm679⟩ := traceEqSum p (inrE (depA r (m+1))) K w _ _ R ρ c hρ hR0Aux hRs hIdealEqSMon hIsGtOne
  have hRenameIdL: ∀ a ∈ G.support, idlEqP p 1 a ≤ fac5 r m N := by
    intro a ha
    have h1:(weight w a:ℝ) ≤ (((Fintype.card (inrE (depA r (m+1)))+2)*c:ℕ):ℝ) :=
      Nat.cast_le.2 (sm679 a ha)
    rw [weightEqPowP71 p a, cardEqDep, hc] at h1
    unfold fac5
    push_cast at h1 ⊢
    have h2:idlEqP p 1 a*(p:ℝ)^m ≤
        ((r*(m+1)+2)*N*(r*m).factorial*(N+1)^(r*m))*(p:ℝ)^m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hG0Aux
  set G' := FinsuppWt.comp p _ K (idlEqP p 1 a₀) G with hG'
  have hcoeff: ∀ a, G'.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', FinsuppWt.comp, coeff_weightedHomogeneousComponent]
    rfl
  have hMulZeroDistinct:G' ≠ 0 := by
    intro h
    have h1:G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hSmDepEqBy5:G' ∈ smDep2 p _ K 1 (idlEqP p 1 a₀) := by
    refine depIffSupp2.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp:G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hSuppEqBy2:G' ∈ supported K {v:inrE (depA r (m+1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hMvPEqZero ⊢
    intro v hvAux
    obtain ⟨d, hd, hValPoly⟩ := (mem_vars_iff_mem_support v).1 hvAux
    exact hMvPEqZero ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hValPoly⟩)
  have hIdealDepEqBy:G' ∈ idealDep p ((2*(r*m)+1)*(1:ℕ)) Q := by
    have h := FinsuppWt.depSm (δ := idlEqP p 1 a₀) hγ hGLeJ 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (idealDep p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (FinsuppWt.suppMem3 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hEq34⟩ := low p K r m G' (idlEqP p 1 a₀) hMulZeroDistinct hSuppEqBy2 hSmDepEqBy5
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hRenameIdL a₀ ha₀)
  · rw [hEq34]
    refine FinsuppWt.idealBd ?_ Q (FinsuppWt.idealDepMem hIdealDepEqBy I)
    push_cast
    linarith
end Arithmetic.WittVan
end
end

/- P.M86852 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
variable {σ A:Type} [CommRing A]
/-- 核对(F*G).coeff c与系数相等 -/
private theorem coeffEqHom (w:σ → ℝ) (F G:MvPolynomial σ A) (m n:ℝ)
    (hF: ∀ x ∈ F.support, m ≤ weight w x) (hG: ∀ y ∈ G.support, n ≤ weight w y) (c:σ →₀ ℕ)
    (hc:weight w c = m+n) :
    (F*G).coeff c = (weightedHomogeneousComponent w m F*weightedHomogeneousComponent w n G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun idealQuotient hxy => ?_
  have hsum:weight w idealQuotient.1+weight w idealQuotient.2 = m+n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx:F.coeff idealQuotient.1 = 0
  · simp [hx]
  by_cases hy:G.coeff idealQuotient.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w idealQuotient.1 = m by linarith, show weight w idealQuotient.2 = n by linarith]
/-- 选取c控制weight w c -/
private theorem wtBd [IsDomain A] (w:σ → ℝ) (F G:MvPolynomial σ A) (a:σ →₀ ℕ)
    (ha:a ∈ F.support) (b:σ →₀ ℕ) (hb:b ∈ G.support) :
    ∃ c ∈ (F*G).support, weight w c ≤ weight w a+weight w b := by
  classical
  obtain ⟨a₀, ha₀, hminAux⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, hSuppMinIm⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀:F₀ ≠ 0 := fun h => by
    have := congrArg (fun P:MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀:G₀ ≠ 0 := fun h => by
    have := congrArg (fun P:MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc:weight w c = weight w a₀+weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeffEqHom w F G _ _ hminAux hSuppMinIm c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (hminAux a ha) (hSuppMinIm b hb)
/-- 化简得weight (-w) c=-weight w c -/
private theorem finsupp38 (w:σ → ℝ) (c:σ →₀ ℕ):weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]
/-- 由finsupp38推得wtFinsupp -/
theorem wtFinsupp:IsDomMvP := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨wtBd w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := wtBd (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [finsupp38] at hle
  linarith
end Arithmetic.WittVan
end
end

/- P.M17311 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {r n:ℕ} {q:Ideal (psIdl K (depA r n))}
/-- 改写得Ar40 p q θ (A+B) -/
private theorem mapAddMem {θ:ℝ} {A B:psIdl K (depA r n)} (hA:Ar40 p q θ A) (hB:Ar40 p q θ B) :
    Ar40 p q θ (A+B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)
/-- 分类得Ar40 p q (s+t) (A*B) -/
private theorem idealSumMem {s t:ℝ} {A B:psIdl K (depA r n)} (hA:Ar40 p q s A) (hB:Ar40 p q t B) :
    Ar40 p q (s+t) (A*B) := by
  classical
  intro I hI
  rw [mulEqHasAntidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hdegAux:idlEqP p 1 x.1+idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, mLeAdd]
  by_cases h₁:idlEqP p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))
/-- 对k归纳得Ar40 p q (ρ*δ) R -/
theorem baseEqAddLe:PrIdeal := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base: ∀ A ∈ idealDep p c Q, Ar40 p q δ A := fun A hA I hI =>
    hq (FinsuppWt.idealBd (by linarith) Q (FinsuppWt.idealDepMem hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h:Ar40 p q ((k+1:ℕ)*δ+δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => idealSumMem (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => mapAddMem hx hy
    convert h using 2
    push_cast
    ring
end Arithmetic.WittVan
end
end

/- P.M44334 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP APF.PPM.WCP.DepVec
/-- 用值域定义sa131 -/
private abbrev sa131 (K:Type) [Field K] {r n:ℕ} (S:Set (inrE (depA r n))) :
    Subalgebra K (psIdl (psIdl K (depA r n)) (depA r n)) :=
  (MvPolynomial.mapAlgHom (σ := inrE (depA r n)) (supported K S).val).range
/-- 化简证isRelBind属于sa131 K S -/
private theorem saMem14 (p:ℕ) [Fact p.Prime] (K:Type) [Field K] {r n:ℕ} {S:Set (inrE (depA r n))}
    (hS:ElimInrH S) {u:inrE (depA r n)} (hu:u ∈ S) :
    isRelBind p (depA r n) K (X u) ∈ sa131 K S := by
  have hC: ∀ t ∈ S, C (X t) ∈ sa131 K S := fun t ht =>
    ⟨C ⟨X t, mvPSupported2 ht⟩, by simp⟩
  have hX: ∀ t, (X t:psIdl (psIdl K (depA r n)) (depA r n)) ∈ sa131 K S := fun t => ⟨X t, by simp⟩
  have hc:dep6 p K u ∈ sa131 K S :=
    depMemA u (sa131 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h:isRelBind p (depA r n) K (X u) = dep6 p K u+C (X u)+X u := by rw [dep6]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)
/-- 化简得D p K I F∈supported K S -/
theorem suppSubalg:PrSupported := by
  intro p _ K _ r n S hS I F hF
  have hle:supported K S ≤ (sa131 K S).comap (isRelBind p (depA r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact saMem14 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG':MvPolynomial.mapAlgHom (supported K S).val G = isRelBind p (depA r n) K F := hG
  change ((isRelBind p (depA r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]
end Arithmetic.WittVan
end
end

/- P.M55106 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 选取G使G^p=F -/
private theorem powEqF {p:ℕ} [Fact p.Prime] {σ K:Type} [Field K] [CharP K p] [PerfectRing K p]
    (F:MvPolynomial σ K) (h: ∀ a ∈ F.support, ∀ v, p ∣ a v): ∃ G:MvPolynomial σ K, G^p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha':p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
/-- 整数运算证使v.1.2与0相等 -/
theorem pushNot2:PrIsCl4 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD: ∀ v:inrE (depA r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0:0 < depA r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out:p.Prime).ne_zero)
    have hz:D p K (single (⟨(l, 0), h0⟩:inrE (depA r n)) 1) F = 0 := h _ rfl
    rw [← FinsuppWt.finsupp34 l h0 j hj, hk, pow_succ, mul_apply_eq_comp]
    erw [hz, map_zero]
  have hdvd: ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    FinsuppWt.pDvd (pderivEqZero5 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := powEqF F hdvd
  exact not_irreducible_pow (Fact.out:p.Prime).one_lt.ne' hF
end Arithmetic.WittVan
end
end

/- P.M35199 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 逐分支定义arTuple4 -/
def arTuple4:ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, M => 2*M+arTuple4 l (8*(2*M+1)^2)
/-- 取arTuple2为arTuple4 (n*d) M -/
def arTuple2 (d n M:ℕ):ℕ := arTuple4 (n*d) M
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ]
/-- 定义EvalPairwise -/
def EvalPairwise (s k Q:ℕ) (J:ℝ) (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ):Prop :=
  (∀ l, intHt (z l) ≤ τ l*J ∧ τ l ≤ 1/4) ∧
  (∀ i, CharZeroH k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, CharZeroH k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intHt (eval z (u j f)) ≤ J/4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j+1/k ≤ ∑ f, g j f*(intHt (eval z (u j f))/J))
/-- 要求理想范数中ev为零 -/
def NullSF (n s k p:ℕ) [Fact p.Prime] (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ):Prop :=
  ∀ F ∈ null p (ResGeo.PFC p) n k (fun i => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))^g j f) s,
        ev (ResGeo.PFC p) (fun _:ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0
end
section
variable {ι V:Type} [Fintype ι] [DecidableEq ι] (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) (N:ℝ) (y:V → ι → ℤ)
/-- 逐分支定义smSF31 -/
def smSF31:IhCases ι V → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .t z T θ => (smDep4 dep _ (wittVec2 p _ (y z)) (valLtOne2 T) (θ*N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  | .c ω γ => (smDep6 p dep _ (fun l => (ω l:ℝ)) (γ*N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
/-- 逐分支定义smSm3 -/
def smSm3:sm6 (IhCases ι V) → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .atom a => smSF31 p dep N y a
  | .sup x x' => smSm3 x ⊓ smSm3 x'
  | .inf x x' => smSm3 x ⊔ smSm3 x'
end
end Arithmetic.ConstTuple
end
end

/- P.M09895 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped NNReal BigOperators
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
section valEqZero23
/-- 取explBds16为1/(12*(k:ℝ)^2) -/
def explBds16 (k:ℕ):ℝ := 1/(12*(k:ℝ)^2)
/-- 取expBd28为(k:ℝ)^2+k -/
def expBd28 (k:ℕ):ℝ := (k:ℝ)^2+k
/-- 按条件分段定义explBds23 -/
def explBds23 (k s j:ℕ):ℝ := if j = 0 then 0 else 1/(4*expBd28 k) *
    (explBds16 k/(k:ℝ)^2)^(s-j)
/-- 用积定义explBds12 -/
def explBds12 (k s:ℕ):ℝ := explBds23 k s 1*explBds16 k/(20*(k:ℝ)^2)
/-- 用积定义explBds36 -/
def explBds36 (k s j:ℕ):ℝ := (1+2*((s-j:ℕ):ℝ))*explBds12 k s
/-- 用和定义iocA -/
def iocA (k s j:ℕ):ℝ := explBds12 k s+expBd28 k * ∑ i ∈ Finset.Ioc j s, explBds23 k s i
/-- 用下取整定义expBd51 -/
def expBd51 (k s j:ℕ) (N:ℝ):ℕ := ⌊explBds23 k s j*N⌋₊
/-- 用差定义expBd55 -/
def expBd55 (k s j G:ℕ):ℝ := G *
    (explBds23 k s j-2*explBds23 k s (j-1)-4*explBds12 k s)-4*explBds12 k s
/-- 用最大值定义max20 -/
def max20 (k s j G:ℕ):ℝ := max 0 (expBd55 k s j G)
/-- 用和定义expBd32 -/
def expBd32 (k s j:ℕ) (γ':ℝ):ℝ := explBds23 k s j*γ'+explBds36 k s j+explBds12 k s
/-- 用上取整定义expBd40 -/
def expBd40 (k s:ℕ):ℕ := ⌈(k:ℝ)/explBds12 k s⌉₊
/-- 通过arTuple2构造arIneq -/
def arIneq (d n k s:ℕ):ℕ := Arithmetic.ConstTuple.arTuple2 d n (expBd40 k s)
/-- 用商定义explBds64 -/
def explBds64 (k s j:ℕ):ℝ :=
    ((k:ℝ)^2/(3*explBds16 k)+2)^(j+1)/(explBds23 k s 1*explBds16 k)
end valEqZero23
/-- 由arIneq构造constFam -/
def constFam (ι:Type) [Fintype ι] (n s k:ℕ):ℕ := arIneq (Fintype.card ι) n k s
/-- 按两类分支定义PrSet -/
abbrev PrSet (ι κ φ:Type) (s:ℕ):Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
/-- 赋予PrSet ι κ φ s可判等性 -/
noncomputable instance (priority := high) priorityA (ι κ φ:Type) (s:ℕ) :
    DecidableEq (PrSet ι κ φ s) := Classical.decEq _
/-- 由Unit构造PtsAux -/
abbrev PtsAux (ι:Type) (s B:ℕ):Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B+1)))
section sgElim2
variable (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ)
/-- 逐分支定义depth3 -/
def depth3:PrSet ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n
variable {ι κ φ s k}
variable (κ)
open Classical in
/-- 用筛选集定义univFilter5 -/
def univFilter5 (i:Fin s):Finset (PrSet ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
/-- 用筛选集定义univFilter29 -/
def univFilter29:Finset (PrSet ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
open Classical in
/-- 定义smAr -/
def smAr (i:Fin s):sm6 (Arithmetic.IhCases (PrSet ι κ φ s) (PtsAux ι s (constFam ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (univFilter5 κ i) (2*explBds12 k s)))
    ((Finset.univ:Finset (ι → Fin (constFam ι n s k+1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (univFilter5 κ i) (2*explBds12 k s)))
/-- 定义smAr2 -/
def smAr2:sm6 (Arithmetic.IhCases (PrSet ι κ φ s) (PtsAux ι s (constFam ι n s k))) :=
    .atom (.t (.inl ()) (univFilter29 κ) (explBds12 k s))
end sgElim2
section valBd9
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
open Classical in
/-- 逐分支定义evalDep -/
def evalDep (n:ℕ) (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) :
    PtsAux ι s (constFam ι n s k) → PrSet ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m:ℤ)
    | .inr (.inl c) => eval (fun m => (g m:ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m:ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m:ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0
/-- 组合inrE数据得到elimInr45 -/
def elimInr45 (n:ℕ) (v:inrE (fun _:ι => n)):inrE (depth3 ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 用重标号定义sf20 -/
def sf20 (p:ℕ) [Fact p.Prime] (n:ℕ) :
    psIdl (ResGeo.PFC p) (fun _:ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p)
    (depth3 ι κ φ n s) :=
  rename (elimInr45 (κ := κ) (φ := φ) (s := s) n)
end valBd9
end ExpBd.DepZM
end
end
end

/- P.M87160 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped NNReal BigOperators
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 要求整点中比较smDep4的取值 -/
def PrDep21:Prop :=
    ∀ {ι:Type} [Fintype ι] [DecidableEq ι] (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) (y y':ι → ℤ)
    (T T':Finset ι) (θ:ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p:ℤ)^dep l]) → T ⊆ T' →
  smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y) (valLtOne2 T) θ ≤
    smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y') (valLtOne2 T') θ
/-- 要求Q属于smDep4 -/
def ArFm:Prop := ∀ (d n M:ℕ) (p:ℕ) [Fact p.Prime], Arithmetic.ConstTuple.arTuple2 d n M < p →
    ∀ (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (ι:Type) [Fintype ι] [DecidableEq ι]
        (dep:ι → ℕ)
      (Ξ:ι → MvPolynomial (Fin d) ℤ) (e₀:ℕ) (T:Finset ι) (N θ θ':ℝ) (Q:psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀*N ≤ M*θ → Q ∈
          smDep p dep K 1 N →
      (∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic.ConstTuple.arTuple2 d n M) →
        Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ'+θ)) →
      ∀ z:Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 定义ZMOD5 -/
def ZMOD5 (p n:ℕ) {V L:Type} (y y':V → L → ℤ):Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p:ℤ)^n]
/-- 用交定义smSF20 -/
def smSF20 (p:ℕ) [Fact p.Prime] (n k:ℕ) (r:Pt p κ (psIdl (ResGeo.PFC p) fun _:ι => n))
    (τ:ι → ℝ) (γ:ℕ → ℝ)
    (U:ℕ → φ → psIdl (ResGeo.PFC p) fun _:ι => n) (j:ℕ) :
        Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _:ι => n) :=
  smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ Arithmetic.sm15 p _ n k r ⊔ Arithmetic.null p _ n k r τ γ U j)*smDep p
        _ _ 1 k
end
/-- 用和控制Arithmetic.intHt -/
def MvPCard33:Prop :=
    ∀ (ι:Type) [Fintype ι] (k Q B:ℕ) (J:ℝ) (F:MvPolynomial ι ℤ) (x:ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → Arithmetic.CharZeroH k Q J F →
  Arithmetic.intHt (eval (fun m => (x m:ℤ)) F) ≤ J/Q+(k+1)*Real.log ((B+2)*(k+1))
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ} (p:ℕ) [Fact p.Prime]
    (N:ℝ)
/-- 要求存在h满足归属条件 -/
def SmSF2 (y:PtsAux ι s (constFam ι n s k) → PrSet ι κ φ s → ℤ)
    (w:sm6 (Arithmetic.IhCases (PrSet ι κ φ s) (PtsAux ι s (constFam ι n s k))))
    (Q:psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)):Prop :=
  ∃ h:Q ∈ smDep5 p (depth3 ι κ φ n s) (ResGeo.PFC p) N,
      (⟨Q, h⟩:smDep5 p (depth3 ι κ φ n s) (ResGeo.PFC p) N) ∈ Arithmetic.ConstTuple.smSm3 p _ N y w
variable (n) in
/-- 组合inrE数据得到elimInr68 -/
def elimInr68 (i:Fin s) (v:inrE (fun _:ι => n)):inrE (depth3 ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
/-- 用重标号定义sf65 -/
def sf65 (i:Fin s) :
    psIdl (ResGeo.PFC p) (fun _:ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p)
    (depth3 ι κ φ n s) :=
  rename (elimInr68 (κ := κ) (φ := φ) n i)
/-- 由aevalId构造sf95 -/
def sf95:Pt p (PrSet ι κ φ s) (psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)) :=
    aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p)
/-- 用差定义sf70 -/
def sf70 (i:Fin s):Pt p ι (psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)) :=
  fun l => sf95 (κ := κ) (φ := φ) (n := n) p (.inl l) -
      sf95 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end
/-- 验证整点的SmSF2 -/
def CardMvP15:Prop := PrDep21 →
    ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
      (N:ℝ)
    (y':PtsAux ι s (constFam ι n s k) → PrSet ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        ZMOD5 p n y' (evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (B:ProjH (fun _:κ => n)) (A:psIdl (ResGeo.PFC p) (depth3 ι κ φ n s))
        (DA:ℝ),
      3*explBds12 k s*N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k*idlEqP p 1 B+DA < N →
      SmSF2 p N y' (smAr κ n i ⊓ smAr2 κ n)
          (sf20 (κ := κ) (φ := φ) (s := s) p n
        (ev (ResGeo.PFC p) (fun _:κ => n)
            (fun c => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c))
          (monomial B 1))*A)
/-- 验证整点的SmSF2 -/
def CardMvP13:Prop := PrDep21 →
    ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
      (N:ℝ)
    (y':PtsAux ι s (constFam ι n s k) → PrSet ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        ZMOD5 p n y' (evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (f:φ) (gg:ℝ) (E:ℕ) (A:psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)) (DA:ℝ),
      0 ≤ gg → (gg+3*explBds12 k s)*N < E → A ∈ smDep p _ _ 1 DA → k*(E:ℝ)+DA < N →
      SmSF2 p N y' (smAr κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg+explBds12 k s)))
        (sf20 (κ := κ) (φ := φ) (s := s) p n
            (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f)))^E*A)
/-- 要求存在S满足有界条件 -/
def CardMvP12:Prop := PrDep21 →
    ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z:ι → ℤ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
      (N:ℝ)
    (y':PtsAux ι s (constFam ι n s k) → PrSet ι κ φ s → ℤ),
        ZMOD5 p n y' (evalDep (s := s) (k := k) n z ρ u) →
    ∀ (i:Fin s) (C:psIdl (ResGeo.PFC p) (fun _:ι => n))
        (A:psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)) (ElimCardValuationSubringCondition DA:ℝ),
      0 < (i:ℕ) → C ∈ smDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ smDep p _ _ 1 DA → ElimCardValuationSubringCondition+DA < N →
      ∃ S:Finset (ProjH (fun _:ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2*explBds12 k s*N ∧
          sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _:ι => n) (sf70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ smDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i':Fin s, i' < i → sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _:ι => n) (sf70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (univFilter5 κ i')) (2*explBds12 k s*N)) ∧
        SmSF2 p N y' (smAr κ n i) (sf20 (κ := κ) (φ := φ) (s := s) p n C*A -
          ∑ J ∈ S, sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _:ι => n) (sf70 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1)*A)
/-- 定义MvPPr9 -/
def MvPPr9:Prop :=
    ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ) (ρ:κ → MvPolynomial ι ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, sf20 (κ := κ) (φ := φ) (s := s) p n
      (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      smDep p (depth3 ι κ φ n s) (ResGeo.PFC p) 1 k) ∧
  ∀ B:ProjH (fun _:κ => n), sf20 (κ := κ) (φ := φ) (s := s) p n
      (ev (ResGeo.PFC p) (fun _:κ => n)
          (fun c => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) ∈
    smDep p (depth3 ι κ φ n s) (ResGeo.PFC p) 1 (k*idlEqP p 1 B)
end ExpBd.DepZM
end
end
end

/- P.M33131 -/
section
section
noncomputable section
namespace ExpBd.DepZM
/-- 分类得0≤explBds23 k s j -/
theorem valNonneg338 (k s j:ℕ):0 ≤ explBds23 k s j := by
  unfold explBds23 expBd28 explBds16
  split_ifs <;> positivity
/-- 将explBds23化为积 -/
private theorem pow1180 {k s j:ℕ} (hj:j ≠ 0) :
    explBds23 k s j = 1/(4*expBd28 k)*(explBds16 k/(k:ℝ)^2)^(s-j) := by
  simp only [explBds23, hj, ↓reduceIte]
/-- 展开得0≤explBds16 k -/
theorem valNonneg216 (k:ℕ):0 ≤ explBds16 k := by
  unfold explBds16; positivity
section PrSet
variable {ι κ φ:Type} {n s k:ℕ}
/-- 展开得depth3 ι κ φ n s l≤n -/
theorem nBd19 (hn:0 < n) (l:PrSet ι κ φ s):depth3 ι κ φ n s l ≤ n := by
  unfold depth3; split <;> omega
end PrSet
section BirationalD
variable {k s:ℕ} (hk:1 ≤ k)
include hk
/-- 展开得0<expBd28 k -/
theorem valPos128:0 < expBd28 k := by
  have:(0:ℝ) < k := Nat.cast_pos.2 hk
  unfold expBd28; positivity
/-- 多项式估算证商的上下界 -/
theorem powPos29 :
    0 < explBds16 k/(k:ℝ)^2 ∧ explBds16 k/(k:ℝ)^2 ≤ 1/12 := by
  have h:(1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold explBds16
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
/-- 改写得0<explBds23 k s (j+1) -/
theorem addPos10 (j:ℕ):0 < explBds23 k s (j+1) := by
  have := valPos128 hk
  have := (powPos29 hk).1
  rw [pow1180 j.succ_ne_zero]
  positivity
/-- 用explBds23控制乘12的积 -/
theorem mulLeAdd43 {j:ℕ} (hj:j < s):12*explBds23 k s j ≤ explBds23 k s (j+1) := by
  rcases j with _ | j
  · simpa [explBds23] using (addPos10 (s := s) hk 0).le
  have e:explBds23 k s (j+1) =
      explBds23 k s (j+1+1)*(explBds16 k/(k:ℝ)^2) := by
    rw [pow1180 j.succ_ne_zero, pow1180 (j+1).succ_ne_zero,
      show s-(j+1) = s-(j+1+1)+1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (powPos29 hk).2
    (addPos10 (s := s) hk (j+1)).le
  linarith
/-- 以乘2的积约束和式 -/
theorem rangeLeMul6 {j:ℕ} (hj:j ≤ s) :
    ∑ i ∈ Finset.range j, explBds23 k s (i+1) ≤ 2*explBds23 k s j := by
  induction j with
  | zero => simp [explBds23]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), mulLeAdd43 hk (show j < s by omega), valNonneg338 k s j]
/-- 推出expBd28 k*explBds23 k s j≤1/4 -/
theorem mulBd218 (j:ℕ):expBd28 k*explBds23 k s j ≤ 1/4 := by
  have hq := valPos128 hk
  obtain ⟨h0, h12⟩ := powPos29 hk
  rw [explBds23]
  split_ifs
  · norm_num
  · have h1:(explBds16 k/(k:ℝ)^2)^(s-j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e:expBd28 k/(4*expBd28 k) = 1/4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith
omit hk in
/-- 环化简，将explBds12化为积 -/
theorem pow95:explBds12 k s = explBds23 k s 1*(explBds16 k/(k:ℝ)^2)/20 := by
  rw [explBds12]; ring
/-- 改写得0<explBds12 k s -/
theorem valPos159:0 < explBds12 k s := by
  have := addPos10 (s := s) hk 0
  have := (powPos29 hk).1
  rw [pow95]; positivity
/-- 用explBds23控制乘240的积 -/
theorem mulLeAdd35 {j:ℕ} (hj:j < s) :
    240*explBds12 k s ≤ explBds23 k s (j+1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (powPos29 hk).2
      (addPos10 (s := s) hk 0).le
    rw [pow95]
    linarith
  | succ j ih =>
    linarith [ih (by omega), mulLeAdd43 hk hj, addPos10 (s := s) hk j]
omit hk in
/-- 用外延性，将iocA化为和 -/
theorem ioc18 {j:ℕ} (hj:j < s) :
    iocA k s j = iocA k s (j+1)+expBd28 k*explBds23 k s (j+1) := by
  have e:Finset.Ioc j s = insert (j+1) (Finset.Ioc (j+1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [iocA, iocA, e, Finset.sum_insert (by simp)]
  ring
/-- 对j归纳得iocA k s j≤iocA k s i -/
theorem iocBd6 {i j:ℕ} (h:i ≤ j) (hj:j ≤ s):iocA k s j ≤ iocA k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := ioc18 (k := k) (show j < s by omega)
    have := mul_pos (valPos128 hk) (addPos10 (s := s) hk j)
    linarith [ih (by omega)]
/-- 线性组合得iocA k s j≤2/3 -/
theorem iocBd7 (hs:0 < s) {j:ℕ} (hj:j ≤ s):iocA k s j ≤ 2/3 := by
  refine (iocBd6 hk j.zero_le hj).trans ?_
  have e: ∑ i ∈ Finset.Ioc 0 s, explBds23 k s i =
      ∑ i ∈ Finset.range s, explBds23 k s (i+1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (explBds23 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul6 (s := s) hk le_rfl) (valPos128 hk).le
  have h5:1 ≤ expBd28 k := by
    have:(1:ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold expBd28; nlinarith
  have h6Aux := le_mul_of_one_le_left (addPos10 (s := s) hk 0).le h5
  rw [iocA, e]
  linarith [mulBd218 (s := s) hk s, mulBd218 (s := s) hk 1,
    mulLeAdd35 hk hs]
/-- 用explBds36控制和 -/
theorem addBd317 {i j:ℕ} (h:i < j) (hj:j ≤ s) :
    explBds36 k s j+2*explBds12 k s ≤ explBds36 k s i := by
  have h1:((s-j:ℕ):ℝ)+1 ≤ (s-i:ℕ) := by
    exact_mod_cast (show s-j+1 ≤ s-i by omega)
  have := mul_le_mul_of_nonneg_right h1 (valPos159 (s := s) hk).le
  unfold explBds36
  linarith
end BirationalD
end ExpBd.DepZM
end
end
end

/- P.M53202 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
open APF.PPM.WCP.SuppWt (qMemDep2 qDep4 depDep7 qDep2
  univEqOne valNonneg21)
section carrierCoeff
variable {p:ℕ} [Fact p.Prime] {σ:Type} {m:ℕ}
  {L:Type} [DecidableEq L] {dep:L → ℕ} {K:Type} [CommRing K] {γ:ℝ}
/-- 推出WVD.AnalyticAtH Φ g m (a-b) -/
private theorem subEqNeg4 {S:Type} [CommRing S] {Φ:WVD.MulSubgroups S} {g:ℤ} {a b:WittVector p S}
    (ha:WVD.AnalyticAtH Φ g m a) (hb:WVD.AnalyticAtH Φ g m b):WVD.AnalyticAtH Φ g m (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.exAlgClos
omit [Fact (Nat.Prime p)] in
/-- 改写证ev属于和式 -/
private theorem monomialSum2 [Fintype σ] [DecidableEq σ] {S:Type} [CommRing S]
    [Algebra K S] {Φ:WVD.MulSubgroups S} (hm:Monotone Φ.F) (hK: ∀ c:K, algebraMap K S c ∈ Φ.F 0)
    {z:Pt p σ S} {g:ℤ} (hz: ∀ l, WVD.AnalyticAtH Φ g m (z l)) (I:ProjH (fun _:σ => m+1)) (c:K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l:ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
omit [Fact (Nat.Prime p)] in
/-- 核对积与g*idlEqP p 1 I相等 -/
private theorem sumEqMul15 [Fintype σ] [DecidableEq σ] (g:ℤ)
    (I:ProjH (fun _:σ => m+1)) :
    ((g * ∑ l, (domDeg p I l:ℤ):ℤ):ℝ)*p/(p:ℝ)^(m+1) = g*idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 改写证ev属于smDep -/
theorem monomialDep4 [Finite σ] (hn: ∀ l, dep l ≤ m+1) {T:Finset L}
    {z:Pt p σ (psIdl K dep)} {g:ℤ} (hz: ∀ l, WVD.AnalyticAtH (dep4 p dep K (m+1) T) g m (z l))
    (I:ProjH (fun _:σ => m+1)) (c:K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g*idlEqP p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← sumEqMul15]
  exact qDep4 hn (monomialSum2 (Φ := dep4 p dep K (m+1) T)
    (WVD.monotoneMvP _) (fun c => WVD.mvPMem _ c) hz I c)
/-- 转换数域证ev属于smDep -/
theorem smDepMem29 [Finite σ] (hn: ∀ l, dep l ≤ m+1) {T:Finset L}
    {z:Pt p σ (psIdl K dep)} {g:ℤ} (hg:0 ≤ g)
    (hz: ∀ l, WVD.AnalyticAtH (dep4 p dep K (m+1) T) g m (z l)) {A:psIdl K (fun _:σ => m+1)}
    (hA:A ∈ smDep p _ K 1 γ) :
    ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g*γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_
    (monomialDep4 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 改写证ev属于smDep4 -/
theorem monomialMemDep6 [Finite σ] (hn: ∀ l, dep l ≤ m+1) {T:Finset L}
    {y:Pt p L K} {z:Pt p σ (psIdl K dep)}
    (hz: ∀ l, WVD.AnalyticAtH (dep10 dep K (m+1) T y) (-1) m (z l)) {I:ProjH (fun _:σ => m+1)}
    (hI:γ < idlEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := monomialSum2 (K := K) (Φ := dep10 dep K (m+1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      change algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul15, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end carrierCoeff
/-- 对l归纳证q属于smSm3 -/
private theorem qMemSubmoduleSubfieldP204 {L V:Type} [DecidableEq L] {p:ℕ}
    [Fact p.Prime] {dep:L → ℕ} {N:ℝ} {y:V → L → ℤ} {q:smDep5 p dep (ResGeo.PFC p) N}
    (x₀:sm6 (Arithmetic.IhCases L V)) (l:List (sm6 (Arithmetic.IhCases L V)))
    (h0:q ∈ Arithmetic.ConstTuple.smSm3 p dep N y x₀) (hl: ∀ w ∈ l, q ∈ Arithmetic.ConstTuple.smSm3 p dep N y w) :
    q ∈ Arithmetic.ConstTuple.smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩
section points
variable {ι κ φ:Type} {m s:ℕ} {p:ℕ} [Fact p.Prime]
variable (p) in
/-- 由sf95构造sf107 -/
def sf107 (i:Fin s):Pt p ι (psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s)) :=
  fun l => sf95 (κ := κ) (φ := φ) (n := m+1) p (.inr (.inr (.inr (.inl (i, l)))))
variable (p) in
/-- 由sf95构造sf115 -/
def sf115:Pt p ι (psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s)) :=
  fun l => sf95 (κ := κ) (φ := φ) (n := m+1) p (.inl l)
/-- 逐点，将和写作sf115值 -/
theorem sf118 (i:Fin s) :
    sf107 (κ := κ) (φ := φ) (m := m) p i+sf70 (κ := κ) (φ := φ) (n := m+1) p i =
      sf115 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, sf107, sf115, sf70]
  abel
/-- 把ev化为sf20 -/
theorem sfGt6 :
    ev (ResGeo.PFC p) (fun _:ι => m+1) (sf115 (κ := κ) (φ := φ) (m := m) (s := s) p) =
      sf20 (κ := κ) (φ := φ) (s := s) p (m+1) := by
  refine algHom_ext fun v => ?_
  rw [depEqCoeff, sf20, rename_X]
  change (aevalId p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [aevalId, WittVector.coeff_mk,
    show v.1.2 < depth3 ι κ φ (m+1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl
/-- 把ev化为sf65 -/
theorem sfGt5 (i:Fin s) :
    ev (ResGeo.PFC p) (fun _:ι => m+1) (sf107 (κ := κ) (φ := φ) (m := m) p i) =
      sf65 (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [depEqCoeff, sf65, rename_X]
  change (aevalId p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [aevalId, WittVector.coeff_mk,
    show v.1.2 < depth3 ι κ φ (m+1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl
/-- 改写验证WVD.AnalyticAtH -/
private theorem depMem35 [Finite (PrSet ι κ φ s)] (T:Finset (PrSet ι κ φ s))
    (t:PrSet ι κ φ s) (ht:depth3 ι κ φ (m+1) s t = m+1) :
    WVD.AnalyticAtH (dep4 p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (m+1) T)
      (if t ∈ T then 1 else 0) m (sf95 (κ := κ) (φ := φ) (n := m+1) p t) :=
  have := Fintype.ofFinite (PrSet ι κ φ s)
  (depMem3 T t m).ofeqA (by rw [ht, Nat.sub_self, pow_zero])
/-- 由单调性验证WVD.AnalyticAtH -/
theorem depSF12 [Finite (PrSet ι κ φ s)] (T:Finset (PrSet ι κ φ s))
    (i:Fin s) (l:ι) :
    WVD.AnalyticAtH (dep4 p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (m+1) T) 1 m
      (sf70 (κ := κ) (φ := φ) (n := m+1) p i l) :=
  have h t (ht:depth3 ι κ φ (m+1) s t = m+1) :=
    (depMem35 (p := p) T t ht).mono (WVD.monotoneMvP _) (by split_ifs <;> norm_num)
  subEqNeg4 (h _ rfl) (h _ rfl)
variable [Fintype ι] [Fintype κ] [Fintype φ]
/-- 按定义验证WVD.AnalyticAtH -/
theorem depSF15 (i:Fin s) (l:ι) :
    WVD.AnalyticAtH (dep4 p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (m+1) Finset.univ) 1 m
      (sf107 (κ := κ) (φ := φ) (m := m) p i l) :=
  (depMem35 Finset.univ _ rfl).ofeqA (by simp)
/-- 按定义验证WVD.AnalyticAtH -/
theorem depSF11 {i i':Fin s} (hi:i' < i) (l:ι) :
    WVD.AnalyticAtH (dep4 p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (m+1) (univFilter5 κ i'))
      0 m (sf107 (κ := κ) (φ := φ) (m := m) p i l) := by
  have h:(.inr (.inr (.inr (.inl (i, l)))):PrSet ι κ φ s) ∉ univFilter5 κ i' := by
    simp [univFilter5, not_le.2 hi]
  exact (depMem35 (univFilter5 κ i') _ rfl).ofeqA (by simp [h])
/-- 用h推出WVD.AnalyticAtH -/
theorem depSF13 (i:Fin s) (y:PrSet ι κ φ s → ℤ)
    (hy: ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p:ℤ)^(m+1)])
    (l:ι) :
    WVD.AnalyticAtH (dep10 (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (m+1) (univFilter5 κ i)
      (wittVec2 p _ y)) (-1) m (sf70 (κ := κ) (φ := φ) (n := m+1) p i l) := by
  set R := psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s)
  set Φ := dep10 (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (m+1) (univFilter5 κ i)
    (wittVec2 p (ResGeo.PFC p) y)
  have hmem (t:PrSet ι κ φ s) (ht:t ∈ univFilter5 κ i)
      (hd:depth3 ι κ φ (m+1) s t = m+1) :
      WVD.AnalyticAtH Φ (-1) m (aevalId p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) t-wittVec2 p R y t) := by
    have h := depMem9 (dep := depth3 ι κ φ (m+1) s) (K := ResGeo.PFC p)
      (n := m+1) (univFilter5 κ i) (wittVec2 p (ResGeo.PFC p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, Pt.wittVecE4] at h
    exact h
  have hE :
      WVD.AnalyticAtH Φ (-1) m (wittVec2 p R y (.inl l)-wittVec2 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht:WittVector.truncate (m+1)
        (wittVec2 p R y (.inl l)-wittVec2 p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, wittVecE5 (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have hmainA := hmem (.inl l) (by simp [univFilter5]) rfl
  have hElim3 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [univFilter5]) rfl
  have key:sf70 (κ := κ) (φ := φ) (n := m+1) p i l =
      (aevalId p _ (ResGeo.PFC p) (.inl l)-wittVec2 p R y (.inl l) -
        (aevalId p _ (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittVec2 p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittVec2 p R y (.inl l)-wittVec2 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold sf70 sf95
    abel
  rw [key]
  exact (subEqNeg4 hmainA hElim3).add hE
end points
/-- 用sum_congr推出CardMvP12 -/
theorem explBds66:CardMvP12 := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A ElimCardValuationSubringCondition DA _ hC hA hN
  obtain ⟨m, rfl⟩: ∃ m, n = m+1 := ⟨n-1, by omega⟩
  classical
  have hDepPos_3 := nBd19 (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set hNMem3 := 2*explBds12 k s*N
  set term:ProjH (fun _:ι => m+1) → psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s) := fun J =>
    sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
      ev (ResGeo.PFC p) (fun _:ι => m+1) (sf70 (κ := κ) (φ := φ) (n := m+1) p i)
        (monomial J 1) with htermA
  set S := (isRelBind p (fun _:ι => m+1) (ResGeo.PFC p) C).support
  have hZMod7:sf20 (κ := κ) (φ := φ) (s := s) p (m+1) C = ∑ J ∈ S, term J := by
    rw [← sfGt6 (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← sf118 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [sfGt5]
  have hdegAux (J:ProjH (fun _:ι => m+1)):term J ∈ smDep p _ _ 1 ElimCardValuationSubringCondition := by
    have hB := smDepMem29 hDepPos_3 zero_le_one (depSF15 (p := p) i) (depMem J hC)
    have hH := monomialDep4 hDepPos_3 (depSF12 (p := p) Finset.univ i) J 1
    rw [sfGt5, univEqOne] at hB
    rw [univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by simp) (mulDep hB hH)
  have hoff (J:ProjH (fun _:ι => m+1)) (hJA:idlEqP p 1 J ≤ hNMem3) (i':Fin s) (hi':i' < i) :
      term J ∈ smDep p _ _ (valLtOne2 (univFilter5 κ i')) hNMem3 := by
    have hB := smDepMem29 hDepPos_3 le_rfl (depSF11 (p := p) hi') (depMem J hC)
    have hH := monomialDep4 hDepPos_3 (depSF12 (p := p) (univFilter5 κ i') i) J 1
    rw [sfGt5] at hB
    exact qMemDep2 (fun _ => le_rfl) (by simpa using hJA) (mulDep hB hH)
  refine ⟨S.filter (fun J => idlEqP p 1 J ≤ hNMem3), fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  have hsplit:sf20 (κ := κ) (φ := φ) (s := s) p (m+1) C*A -
      ∑ J ∈ S.filter (fun J => idlEqP p 1 J ≤ hNMem3), term J*A =
        ∑ J ∈ S.filter (fun J => ¬ idlEqP p 1 J ≤ hNMem3), term J*A := by
    rw [hZMod7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => idlEqP p 1 J ≤ hNMem3)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have hptAux (g:ι → Fin (constFam ι (m+1) s k+1)) :
      ∑ J ∈ S.filter (fun J => ¬ idlEqP p 1 J ≤ hNMem3), term J*A ∈
        smDep4 (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) (wittVec2 p _ (y' (.inr (.inr (i, g)))))
          (valLtOne2 (univFilter5 κ i)) hNMem3 := by
    have hy (l:ι):y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p:ℤ)^(m+1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [evalDep, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J hJA => ?_
    have hI := monomialMemDep6 hDepPos_3 (depSF13 (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 hJA).2)
    have e:term J*A = ev (ResGeo.PFC p) (fun _:ι => m+1)
        (sf70 (κ := κ) (φ := φ) (n := m+1) p i) (monomial J 1) *
          (sf65 (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C)*A) := by
      simp only [htermA]
      ring
    rw [e]
    exact mulDep5 (valNonneg21 _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha =>
    (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN, ?_⟩
  exact qMemSubmoduleSubfieldP204 _ _ (hptAux _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux g
end ExpBd.DepZM
end
end
end

/- P.M71072 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 组合sz与facBd等结构 -/
class CardAbs.{u} : Type (u+1) where
  sz:ℕ → ℕ
  facBd: ∀ k, 100*k^3+24 ≤ sz k
  normLePow:ℕ → ℕ → ℕ → ℕ
  powBd92: ∀ d n M, normLePow d n M ≤ arTuple2 d n M
variable [CardAbs]
/-- 定义ExpCarrier5 -/
abbrev ExpCarrier5 (ι φ:Type) (s k:ℕ):Type :=
  (ι → Fin (CardAbs.sz k)) × (Fin s → Fin (k*k*CardAbs.sz k+1)) × (Fin s → φ → Fin (k+1)) ×
      (Fin s → φ → Bool)
/-- 通过normLePow构造constFam -/
def constFam (ι:Type) [Fintype ι] (n s k:ℕ):ℕ := CardAbs.normLePow (Fintype.card ι) n
    (DepZM.expBd40 k s)
/-- 用castLE定义castLeSucc -/
def castLeSucc {ι:Type} [Fintype ι] {n s k:ℕ} (g:ι → Fin (constFam ι n s k+1))
    (m:ι):Fin (DepZM.constFam ι n s k+1) :=
  (g m).castLE (Nat.succ_le_succ (CardAbs.powBd92 _ _ _))
section ptsFin
variable (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ)
/-- 要求ExpVec含le及pos -/
structure ExpVec:Prop where
  le:s ≤ k
  pos:0 < DepZM.explBds12 k s
  count:DepZM.explBds64 k s s/CardAbs.sz k < (DepZM.explBds12 k s/2)^Fintype.card (inrE
      (DepZM.depth3 ι κ φ n s))
  theta:3 ≤ DepZM.explBds12 k s*CardAbs.sz k
  normLePow:constFam ι n s k < CardAbs.sz k
  log:(k+1:ℝ)*Real.log ((DepZM.arIneq (Fintype.card ι) n k s+2) *
      (k+1))+2 ≤ DepZM.explBds16 k/k*CardAbs.sz k
  unifEqRoot:(k+2)^s*((1+(constFam ι n s k+1)^Fintype.card ι)+4) ≤ CardAbs.sz k
variable {ι κ φ s k}
/-- 用商定义maxLex -/
def maxLex (x:ExpCarrier5 ι φ s k) (l:ι):ℝ≥0 := ((max 2 (x.1 l:ℕ):ℕ):ℝ≥0) /
    (CardAbs.sz k:ℝ≥0)
/-- 逐分支定义lexA -/
def lexA (x:ExpCarrier5 ι φ s k):DepZM.PrSet ι κ φ s → ℝ≥0
  | .inl l => maxLex x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxLex x l
  | _ => 1
/-- 用商定义expBd43 -/
def expBd43 (x:ExpCarrier5 ι φ s k) (i:Fin s):ℝ := (x.2.1 i:ℕ)/(CardAbs.sz k:ℝ)
variable (κ)
open Classical in
/-- 定义smAr -/
def smAr (i:Fin s):sm6 (IhCases (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s
    (DepZM.constFam ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (DepZM.univFilter5 κ i) (2*DepZM.explBds12 k s)))
    ((Finset.univ:Finset (ι → Fin (constFam ι n s k+1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, castLeSucc g))) (DepZM.univFilter5 κ i) (2*DepZM.explBds12
          k s)))
open Classical in
/-- 按条件分段定义univLex -/
def univLex (x:ExpCarrier5 ι φ s k) (i:Fin s):DepZM.PrSet ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ DepZM.univFilter5 κ i then lexA x l else 0
open Classical in
/-- 由z和T构造ptsAux3 -/
def ptsAux3 (x:ExpCarrier5 ι φ s k) (i:Fin s) (Pre:sm6 (IhCases (DepZM.PrSet ι κ φ s)
    (DepZM.PtsAux ι s
    (DepZM.constFam ι n s k)))) :
    SmRules (DepZM.PrSet ι κ φ s) (DepZM.PtsAux ι s (DepZM.constFam ι n s k)) where
  z := .inr (.inl i)
  T := DepZM.univFilter5 κ i
  θ := DepZM.explBds12 k s
  ω := univLex κ x i
  γ := DepZM.expBd32 k s (i+1) (expBd43 x i)
  pl := ((Finset.univ:Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := DepZM.max20 k s (i+1) (x.2.2.1 i f), P :=
        Pre ⊓ smAr κ n i ⊓ DepZM.smAr2 κ n }
/-- 逐分支定义submPts2 -/
def submPts2 (x:ExpCarrier5 ι φ s k):ℕ → sm6 (IhCases (DepZM.PrSet ι κ φ s)
    (DepZM.PtsAux ι s (DepZM.constFam ι n s k)))
  | 0 => DepZM.smAr2 κ n
  | j+1 => if h:j < s then submPts2 x j ⊓ (ptsAux3 κ n x ⟨j, h⟩ (submPts2 x j)).K (.inl
      ()) else submPts2 x j
/-- 用K定义submPts -/
def submPts (x:ExpCarrier5 ι φ s k) (i:Fin s):sm6 (IhCases (DepZM.PrSet ι κ φ s)
    (DepZM.PtsAux ι s
    (DepZM.constFam ι n s k))) :=
  (ptsAux3 κ n x i (submPts2 κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
/-- 由ι和V构造ptsFin -/
def ptsFin (x:ExpCarrier5 ι φ s k):FinRules where
  ι := DepZM.PrSet ι κ φ s
  V := DepZM.PtsAux ι s (DepZM.constFam ι n s k)
  fin := inferInstance
  dec := DepZM.priorityA ι κ φ s
  k := CardAbs.sz k
  n := n
  dep := DepZM.depth3 ι κ φ n s
  τ := lexA x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => ptsAux3 κ n x i (submPts2 κ n x i)
end ptsFin
end ExpBd.AtomDep2
end
end

/- P.M35500 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped NNReal BigOperators
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 推出0≤Arithmetic.intHt c -/
private lemma valNonneg15 (c:ℤ):0 ≤ Arithmetic.intHt c := Real.log_nonneg (le_max_left _ _)
/-- 用指数控制绝对值 -/
private lemma expBd251 {Q:ℕ} {J:ℝ} {c:ℤ} (hQ:0 < Q)
    (h:Q*Arithmetic.intHt c ≤ J): |(c:ℝ)| ≤ Real.exp (J/Q) := by
  have hQ':(0:ℝ) < Q := by exact_mod_cast hQ
  calc |(c:ℝ)| ≤ max 1 |(c:ℝ)| := le_max_right _ _
    _ = Real.exp (Arithmetic.intHt c) := (Real.exp_log (lt_max_of_lt_left one_pos)).symm
    _ ≤ Real.exp (J/Q) := Real.exp_le_exp.2 <| (le_div_iff₀ hQ').2 (by linarith)
/-- 化简得F.support.card≤(k+1)^k -/
private lemma suppLeDeg {ι:Type} [Fintype ι] {k:ℕ} (F:MvPolynomial ι ℤ)
    (hι:Fintype.card ι ≤ k) (hsum: ∀ d ∈ F.support, ∑ i, d i ≤ k) :
    F.support.card ≤ (k+1)^k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _:ι => Finset.range (k+1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => ⇑d) (fun d hd => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        exact fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)).trans (hsum d hd)
    _ = (k+1)^Fintype.card ι := by simp
    _ ≤ (k+1)^k := Nat.pow_le_pow_right k.succ_pos hι
/-- 用和控制Arithmetic.intHt -/
theorem mulNonnegNonneg2:MvPCard33 := by
  intro ι _ k Q B J F x hι hQ hx ⟨hdegAux, hc⟩
  have hJA:0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) (valNonneg15 _)).trans (hc 0)
  have top63:1 ≤ ((B:ℝ)+2)*(k+1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [B.cast_nonneg (α := ℝ)])
      (by linarith [k.cast_nonneg (α := ℝ)])
  have hsum: ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    simpa [Finsupp.sum_fintype] using (le_totalDegree hd).trans hdegAux
  have hmono: ∀ d ∈ F.support, ∏ i, (x i:ℝ)^d i ≤ ((B:ℝ)+1)^k := fun d hd =>
    calc ∏ i, (x i:ℝ)^d i ≤ ∏ i, ((B:ℝ)+1)^d i := by
          gcongr with i
          exact (Nat.cast_le.2 (hx i)).trans (le_add_of_nonneg_right zero_le_one)
      _ = ((B:ℝ)+1) ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B:ℝ)+1)^k := pow_le_pow_right₀ (by simp) (hsum d hd)
  have hvAux: |((eval (fun m => (x m:ℤ)) F:ℤ):ℝ)|
      ≤ (((B:ℝ)+2)*(k+1))^(k+1)*Real.exp (J/Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d:ℝ) * ∏ i, (x i:ℝ)^d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d:ℝ) * ∏ i, (x i:ℝ)^d i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ F.support, Real.exp (J/Q)*((B:ℝ)+1)^k := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_of_nonneg (a := ∏ i, (x i:ℝ)^d i) (by positivity)]
          exact mul_le_mul (expBd251 hQ (hc d)) (hmono d hd) (by positivity)
            (Real.exp_pos _).le
      _ = F.support.card*(((B:ℝ)+1)^k*Real.exp (J/Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (Real.exp _)]
      _ ≤ ((k:ℝ)+1)^k*(((B:ℝ)+1)^k*Real.exp (J/Q)) := by
          gcongr
          exact_mod_cast suppLeDeg F hι hsum
      _ ≤ (((B:ℝ)+2)*(k+1))^(k+1)*Real.exp (J/Q) := by
          rw [← mul_assoc, ← mul_pow, mul_comm ((k:ℝ)+1)]
          gcongr
          calc (((B:ℝ)+1)*(k+1))^k ≤ (((B:ℝ)+2)*(k+1))^k := by
                gcongr; linarith
            _ ≤ (((B:ℝ)+2)*(k+1))^(k+1) := pow_le_pow_right₀ top63 k.le_succ
  have hM:1 ≤ (((B:ℝ)+2)*(k+1))^(k+1)*Real.exp (J/Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ top63) (Real.one_le_exp (by positivity))
  calc Arithmetic.intHt (eval (fun m => (x m:ℤ)) F)
      ≤ Real.log ((((B:ℝ)+2)*(k+1))^(k+1)*Real.exp (J/Q)) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hM hvAux)
    _ = J/Q+(k+1)*Real.log ((B+2)*(k+1)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
        push_cast
        ring
end ExpBd.DepZM
end
end
end

/- P.M20664 -/
section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple DepZM
open APF APF.PPM.WCP
/-- 清分母，将explBds12化为商 -/
theorem pow95 (k s:ℕ) (hk:1 ≤ k) :
    explBds12 k s = 1/((960*k^4*(k^2+k)*(12*k^4)^(s-1):ℕ):ℝ) := by
  have hk0Aux:(k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr:explBds16 k/(k:ℝ)^2 = 1/(12*(k:ℝ)^4) := by unfold explBds16; field_simp
  unfold explBds12 explBds23 expBd28
  rw [ite_eq_right one_ne_zero, hr, div_pow, one_pow]
  unfold explBds16
  push_cast
  field_simp
  ring
/-- 以乘960的积约束2 -/
theorem powBd746 (k s:ℕ) (hk:1 ≤ k):2 ≤
    960*k^4*(k^2+k)*(12*k^4)^(s-1) := by
  have h1:1 ≤ k^4 := Nat.one_le_pow _ _ hk
  have h2:2 ≤ k^2+k := by nlinarith
  have h3:1 ≤ (12*k^4)^(s-1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960*1*2*1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
/-- 将expBd40化为积 -/
theorem pow326 (k s:ℕ) (hk:1 ≤ k) :
    expBd40 k s = k*(960*k^4*(k^2+k)*(12*k^4)^(s-1)) := by
  unfold expBd40
  rw [pow95 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]
/-- 整数运算得0<explBds12 k s -/
theorem valPos111 (k s:ℕ) (hk:1 ≤ k):0 < explBds12 k s := by
  have hX2 := powBd746 k s hk
  have hXPos:(0:ℝ) < ((960*k^4*(k^2+k)*(12*k^4)^(s-1):ℕ):ℝ) := by
    exact_mod_cast (by omega:0 < 960*k^4*(k^2+k)*(12*k^4)^(s-1))
  rw [pow95 k s hk]
  exact one_div_pos.mpr hXPos
section powers
variable {a k s:ℕ}
/-- 推出16*k^4+16*k^3+16≤(2*k+2)^4 -/
theorem powLeMax (k:ℕ):16*k^4+16*k^3+16 ≤ (2*k+2)^4 := by
  have:(2*k+2)^4 = 16*k^4+16*k^3+16+(48*k^3+96*k^2+64*k) :=
      by ring
  omega
/-- 用(2*k+2)的幂控制乘960的积 -/
theorem powBd94 (hk:1 ≤ k) (hs:s ≤ a) :
    960*k^4*(k^2+k)*(12*k^4)^(s-1) ≤ (2*k+2)^(4*a+11) := by
  have q := powLeMax k
  have h₁:960 ≤ (2*k+2)^5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2*k+2 by omega) 5)
  have h₂:k^2+k ≤ (2*k+2)^2 := by nlinarith
  have h₃:(12*k^4)^(s-1) ≤ ((2*k+2)^4)^a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2*k+2)^5*(2*k+2)^4*(2*k+2)^2*((2*k+2)^4)^a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4*a)]
/-- 清分母时用幂控制explBds64 -/
theorem powBd136 (hk:1 ≤ k) (hs:s ≤ a):explBds64 k s s ≤ ((2*k+2:ℕ):ℝ)^(4*(a+1) +
    (4*a+11)) := by
  have hValueEqZero_15:(1:ℝ) ≤ k := by exact_mod_cast hk
  have he:(k:ℝ)^2/(3*explBds16 k) = 4*(k:ℝ)^4 := by
    unfold explBds16; field_simp; ring
  have hc:explBds23 k s 1*explBds16 k = 20*(k:ℝ)^2*explBds12 k s := by
    unfold explBds12; field_simp
  have q := powLeMax k
  have hN:(4*k^4+2)^(s+1)*(960*k^4*(k^2+k)*(12*k^4)^(s-1)) ≤
      (2*k+2)^(4*(a+1)+(4*a+11)) := by
    rw [pow_add (2*k+2) (4*(a+1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (powBd94 hk hs)
  unfold explBds64
  rw [he, hc, pow95 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers
end ExpBd.AtomDep2
end

/- P.M20129 -/
section
section
namespace ExpBd.DepZM
/-- 归纳，比较arTuple4在M和M'处 -/
private theorem arBd32 {l M M':ℕ} (hM:M ≤ M') :
    Arithmetic.ConstTuple.arTuple4 l M ≤ Arithmetic.ConstTuple.arTuple4 l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))
/-- 多项式估算证函数单调 -/
private theorem monotoneGtAr (M:ℕ):Monotone fun l => Arithmetic.ConstTuple.arTuple4 l M :=
  monotone_nat_of_le_succ fun l =>
    (arBd32 (by nlinarith)).trans (Nat.le_add_left _ (2*M))
/-- 整点中arTuple4的上界 -/
theorem arBd15 {l l' M M':ℕ} (hl:l ≤ l') (hM:M ≤ M') :
    Arithmetic.ConstTuple.arTuple4 l M ≤ Arithmetic.ConstTuple.arTuple4 l' M' :=
  (arBd32 hM).trans (monotoneGtAr M' hl)
/-- 用(8*M+8)^(3^l)控制arTuple4 -/
theorem arLePow2 (l M:ℕ):Arithmetic.ConstTuple.arTuple4 l M ≤ (8*M+8)^(3^l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk:3^l ≠ 0 := by positivity
    calc Arithmetic.ConstTuple.arTuple4 (l+1) M = 2*M+Arithmetic.ConstTuple.arTuple4 l (8*(2*M+1)^2) := rfl
      _ ≤ (2*M)^3^l+(8*(8*(2*M+1)^2)+8)^3^l :=
        (add_le_add) (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2*M+(8*(8*(2*M+1)^2)+8))^3^l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8*M+8)^3)^3^l := by gcongr; nlinarith
      _ = (8*M+8)^3^(l+1) := by rw [pow_succ' 3 l, pow_mul]
end ExpBd.DepZM
end
end

/- P.M42359 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped NNReal BigOperators
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
section Degree
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {L:Type} {dep:L → ℕ} {ω:L → ℝ} {x y:ℝ}
  {S S' S'' Z:Submodule K (psIdl K dep)}
omit [Fact (Nat.Prime p)] in
/-- 比较smDep在x和y处 -/
theorem depBd6 (h:x ≤ y):smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
omit [Fact (Nat.Prime p)] in
/-- 用smDep控制积 -/
theorem smDepBd16:smDep p dep K ω x*smDep p dep K ω y ≤ smDep p dep K ω (x+y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulDep h h'
omit [Fact (Nat.Prime p)] in
/-- 归纳得S^b≤smDep p dep K ω (b*x) -/
theorem powLeDep2 (h:S ≤ smDep p dep K ω x) (b:ℕ):S^b ≤ smDep p dep K ω (b*x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans smDepBd16
omit [Fact (Nat.Prime p)] in
/-- 推出S^b≤smDep3 p dep K ω (b*x) -/
theorem powLeSmDep (h:S ≤ smDep3 p dep K ω x) (b:ℕ):S^b ≤ smDep3 p dep K ω (b*x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulDep4 h h')
omit [Fact (Nat.Prime p)] in
/-- 以乘S^e的积约束积 -/
theorem smDepBd17 (e f:ℕ):(S*smDep p dep K ω x)^e*smDep p dep K ω y^f ≤
    S^e*smDep p dep K ω (e*x+f*y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (powLeDep2 le_rfl e) (powLeDep2 le_rfl f)).trans smDepBd16)
omit [Fact (Nat.Prime p)] in
/-- 用Z控制幂 -/
theorem sLeZ {E b c:ℕ} (h:S ≤ smDep p dep K ω y) (h':S' ≤ smDep p dep K ω y)
    (h'':S'' ≤ smDep p dep K ω y)
    (z₁:S^E*smDep p dep K ω (E*x+(b+c:ℕ)*(y+x)) ≤ Z)
    (z₂:S'^b*smDep p dep K ω (b*x+(E+c:ℕ)*(y+x)) ≤ Z)
    (z₃:S''^c*smDep p dep K ω (c*x+(E+b:ℕ)*(y+x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'')*smDep p dep K ω x)^(E+b+c) ≤ Z := by
  have w: ∀ {T:Submodule K (psIdl K dep)}, T ≤ smDep p dep K ω y →
      T*smDep p dep K ω x ≤ smDep p dep K ω (y+x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans smDepBd16
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBd776 (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((smDepBd17 _ _).trans z₃))
  refine (mul_le_mul' (powBd776 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((smDepBd17 _ _).trans z₁) ((smDepBd17 _ _).trans z₂)
end Degree
section dep166
variable {ι κ φ:Type} {p:ℕ} [Fact p.Prime] {n k:ℕ}
  {r:Pt p κ (psIdl (ResGeo.PFC p) fun _:ι => n)} {τ:ι → ℝ} {γ:ℕ → ℝ}
  {U:ℕ → φ → psIdl (ResGeo.PFC p) fun _:ι => n}
/-- 将Arithmetic.null化为并 -/
theorem nullE (j:ℕ) :
    Arithmetic.null p _ n k r τ γ U (j+1) = Arithmetic.null p _ n k r τ γ U j ⊔
    smSF20 p n k r τ γ U j :=
  rfl
/-- 用smDep控制smSF20 -/
theorem smDepBd13 (j:ℕ):smSF20 p n k r τ γ U j ≤ smDep p _ _ 1 k :=
  inf_le_left.trans inf_le_left
/-- 用smDep控制Arithmetic.null -/
theorem arLeDep (j:ℕ):Arithmetic.null p _ n k r τ γ U j ≤ smDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (nullE j).le.trans (sup_le ih (smDepBd13 j))
/-- 归纳时用Z控制和式 -/
theorem arLeZ (m:ℕ → ℕ)
    {Z:Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _:ι => n)} (i:ℕ) (y:ℝ)
    (h: ∀ j < i, smSF20 p n k r τ γ U j^m j *
      smDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a:ℕ)*(k:ℝ)+y) ≤ Z) :
    Arithmetic.null p _ n k r τ γ U i^(1 + ∑ a ∈ Finset.range i, m a)*smDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullE]
    refine (mul_le_mul' (powBd776 (arLeDep i) (smDepBd13 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk: ∀ (e:ℕ) (z:ℝ), smDep p (fun _:ι => n) (ResGeo.PFC p) 1 k^e *
        smDep p _ _ 1 z ≤ smDep p _ _ 1 (e*k+z) :=
      fun e z => (mul_le_mul' (powLeDep2 le_rfl e) le_rfl).trans smDepBd16
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (depBd6 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (depBd6 ?_))).trans (h i (by omega))
      have:(0:ℝ) ≤ m i*k := by positivity
      push_cast
      linarith
end dep166
section CMProps
variable {L V:Type} [DecidableEq L] (p:ℕ) [Fact p.Prime] (dep:L → ℕ) (N:ℝ)
    (y:V → L → ℤ)
/-- 用映射定义smSF28 -/
def smSF28 (w:sm6 (Arithmetic.IhCases L V)):Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (Arithmetic.ConstTuple.smSm3 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
variable {p dep N y}
/-- 按定义证属于smSF28的判据 -/
theorem smIffDep {w:sm6 (Arithmetic.IhCases L V)} {Q:psIdl (ResGeo.PFC p) dep}:Q ∈
    smSF28 p dep N y w ↔
    ∃ h:Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩:smDep5 p dep (ResGeo.PFC p) N) ∈
        Arithmetic.ConstTuple.smSm3 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
/-- 将smSF28化为并 -/
theorem smSF6 (w w':sm6 (Arithmetic.IhCases L V)):smSF28 p dep N y (w ⊓ w') =
    smSF28 p dep N y w ⊔ smSF28 p dep N y w' :=
  Submodule.map_sup _ _ _
/-- 对l归纳证Q属于smSF28 -/
theorem qSF4 {w:sm6 (Arithmetic.IhCases L V)} {l:List (sm6 (Arithmetic.IhCases L V))}
    {Q:psIdl (ResGeo.PFC p) dep}
    (h:Q ∈ smSF28 p dep N y w) (hl: ∀ x ∈ l, Q ∈ smSF28 p dep N y x):Q ∈
        smSF28 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := smIffDep.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := smIffDep.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact smIffDep.2 ⟨h₁, h₂, h₃⟩
end CMProps
end ExpBd.DepZM
end
end
end

/- P.M99057 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped NNReal BigOperators
open APF APF.PPM.WCP MvPolynomial
variable {ι κ φ:Type} {n s:ℕ} {p:ℕ} [Fact p.Prime]
/-- 按定义证sf20属于smDep -/
private theorem sf127 {γ:ℝ} {Q:psIdl (ResGeo.PFC p) fun _:ι => n}
    (hQ:Q ∈ smDep p _ _ 1 γ) :
    sf20 (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (depth3 ι κ φ n s) _ 1 γ :=
  SigDep.renameSmDep (dep := depth3 ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ
/-- 转换数域证grpOver属于smDep -/
private theorem grpDep3 [Finite ι] (hn:0 < n) {k:ℕ} {P:MvPolynomial ι (ResGeo.PFC p)}
    (hP:P.totalDegree ≤ k) :
    grpOver p (fun _:ι => n) (ResGeo.PFC p) P ∈ smDep p (fun _:ι => n) (ResGeo.PFC p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => depIffSupp.2 fun a ha => ?_
  rw [depIffSupp2.1 (grpDep (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP
/-- 整数运算证ev属于smDep -/
private theorem monomialMemDep_4P208 [Finite ι] [Finite κ] (ρ:κ → MvPolynomial ι ℤ) {k:ℕ}
    (hρ: ∀ c, (ρ c).totalDegree ≤ k) (hn:0 < n) (B:ProjH fun _:κ => n) :
    ev (ResGeo.PFC p) (fun _:κ => n)
        (fun c => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1) ∈
      smDep p (fun _:ι => n) (ResGeo.PFC p) 1 (k*idlEqP p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩: ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hu (l:ι):WVD.AnalyticAtH (dep4 p (fun _:ι => m+1) (ResGeo.PFC p) (m+1) Finset.univ)
      1 m (aevalId p (fun _:ι => m+1) (ResGeo.PFC p) l) := by
    simpa using depMem3 (p := p) (dep := fun _:ι => m+1) (K := ResGeo.PFC p)
      (n := m+1) Finset.univ l m
  have hz (c:κ):WVD.AnalyticAtH (dep4 p (fun _:ι => m+1) (ResGeo.PFC p) (m+1) Finset.univ)
      (k:ℤ) m (aeval (aevalId p (fun _:ι => m+1) (ResGeo.PFC p)) (ρ c)) := by
    simpa using ArFm.totalEval (SigDep.monotoneDep (p := p)) zero_le_one hu (hρ c)
  refine SigDep.depMemDep (fun _ => le_rfl) hz (depIffSupp.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
/-- 构造sfSupMono的见证 -/
theorem sfSupMono:MvPPr9 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => sf127 (grpDep3 hn ?_),
    fun B => sf127 (monomialMemDep_4P208 ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)
end ExpBd.DepZM
end
end
end

/- P.M28573 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped NNReal BigOperators
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {L:Type} {dep:L → ℕ} {ω:L → ℝ}
/-- 以(l为首项构造elimInrDep8 -/
def elimInrDep8 (l:L) (h:0 < dep l):inrE dep := ⟨(l, 0), h⟩
omit [Fact p.Prime] in
/-- 将系数写作X值 -/
private theorem evalEqBottom (l:L) (h:0 < dep l) :
    (aevalId p dep K l).coeff 0 = X (elimInrDep8 l h) := by
  simp [aevalId, WittVector.coeff_mk, h, elimInrDep8]
/-- 将algIndepEqZero化为和 -/
theorem dep101 (y:L → ℤ) (l:L) (h:0 < dep l) :
    algIndepEqZero dep K (wittVec2 p K y) (X (elimInrDep8 l h)) = (y l:psIdl K dep)+X (elimInrDep8 l h) := by
  rw [algIndepEqZero, Pt.wittVecE4, depEqCoeff]
  change ((wittVec2 p (psIdl K dep) y+aevalId p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, wittVecE8, evalEqBottom l h]
/-- 对F归纳证差属于smDep3 -/
private theorem evalMemDep {ι:Type} (hω: ∀ l, 0 ≤ ω l)
    (ψ:MvPolynomial ι ℤ →+* psIdl K dep) (g:ι → ℤ)
    (h: ∀ l, ψ (X l)-(g l:psIdl K dep) ∈ smDep3 p dep K ω 1) (F:MvPolynomial ι ℤ) :
    ψ F-((eval g F:ℤ):psIdl K dep) ∈ smDep3 p dep K ω 1 := by
  have mul {Q:psIdl K dep} (R:psIdl K dep) (hQ:Q ∈ smDep3 p dep K ω 1):Q*R ∈ smDep3 p dep K ω 1 := by
    simpa using mulDep4 hQ (depIffSupp3.2 fun a _ => degNonneg hω a:R ∈ smDep3 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e:ψ (F*X l)-((eval g (F*X l):ℤ):psIdl K dep) =
        (ψ F-((eval g F:ℤ):psIdl K dep))*ψ (X l) +
          (ψ (X l)-(g l:psIdl K dep))*((eval g F:ℤ):psIdl K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))
/-- 清分母证幂属于smDep2 -/
theorem depDep29 {l:L} {m:ℕ} (h:0 < dep l) (hl:dep l = m+1)
    (j:ℕ):((X (elimInrDep8 l h)^p^m)^j:psIdl K dep) ∈ smDep2 p dep K ω (j*ω l) := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have e:((p^m:ℕ):ℝ)*(ω l*natBd p (elimInrDep8 l h)) = ω l := by
    change ((p^m:ℕ):ℝ)*(ω l*((p:ℝ)^(0+1)/(p:ℝ)^dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powDep2 (e ▸ SigDep.depDep2 (p := p) (K := K) (ω := ω) (elimInrDep8 l h) (p^m)) j
/-- 推出R*Q^a*R'∈smDep4 dep K y ω θ -/
theorem powDep7 [Finite L] (hω: ∀ l, 0 ≤ ω l)
    {y:Pt p L K} {Q:psIdl K dep} (h:algIndepEqZero dep K y Q ∈ smDep3 p dep K ω 1) {a:ℕ} {θ:ℝ}
    (hθ:θ < a) (R R':psIdl K dep):R*Q^a*R' ∈ smDep4 dep K y ω θ := by
  classical
  have := Fintype.ofFinite L
  rw [mul_comm R, mul_assoc]
  refine mulDep5 hω ?_ _
  rw [smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDep.qDep2 (powDep5 h a) (by rwa [mul_one])
variable {ι κ φ:Type} {m s:ℕ}
/-- 化简证差属于smDep3 -/
theorem wittDep3 {T:Finset (PrSet ι κ φ s)}
    (hT: ∀ l, Sum.inl l ∈ T) (y:PrSet ι κ φ s → ℤ) (F:MvPolynomial ι ℤ) :
    algIndepEqZero (depth3 ι κ φ (m+1) s) _ (wittVec2 p _ y) (sf20 p (m+1)
             (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F:ℤ):psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s)) ∈
        smDep3 p _ _ (valLtOne2 T) 1 := by
  refine evalMemDep (SigDep.valNonneg21 T)
    ((((algIndepEqZero (depth3 ι κ φ (m+1) s) _ (wittVec2 p _ y)).comp ((sf20 p (m+1)).comp
      (grpOver p (fun _:ι => m+1) (ResGeo.PFC p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0:0 < depth3 ι κ φ (m+1) s (.inl l) := Nat.succ_pos m
  have e2:sf20 (κ := κ) (φ := φ) (s := s) p (m+1)
      ((aevalId p (fun _:ι => m+1) (ResGeo.PFC p) l).coeff 0) = X (elimInrDep8 _ h0) := by
    rw [evalEqBottom l (Nat.succ_pos m)]
    exact rename_X _ _
  have e3A:((y (.inl l):ℤ):psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s))^p^m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s)) p m) _
  change algIndepEqZero (depth3 ι κ φ (m+1) s) _ (wittVec2 p _ y) (sf20 p (m+1)
    (grpOver p (fun _:ι => m+1) (ResGeo.PFC p)
      (MvPolynomial.map (Int.castRingHom _) (X l))))-_ ∈ _
  rw [map_X, grpOver, aeval_X, map_pow, map_pow, e2, dep101, Nat.add_sub_cancel,
    (add_pow_char_pow), e3A, add_sub_cancel_left]
  have := SigDep.qDep5
    (depDep29 (p := p) (K := ResGeo.PFC p) (ω := valLtOne2 T) h0 rfl 1)
  simpa [valLtOne2, hT l] using this
/-- 用depBd6推出CardMvP13 -/
theorem supLeSupRight:CardMvP13 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩: ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hk:(1:ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have ideal2: ∀ v l, evalDep (s := s) (k := k) (m+1) z ρ u v l ≡ y' v l
      [ZMOD (p:ℤ)^depth3 ι κ φ (m+1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold depth3; split <;> omega))
  have logDetGt := (sfSupMono ι κ φ (m+1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y:PrSet ι κ φ s → ℤ => wittDep3 (p := p) (m := m)
    (T := univFilter5 (ι := ι) (φ := φ) κ i) (fun l => by simp [univFilter5]) y (u i f)
  generalize sf20 (κ := κ) (φ := φ) (s := s) p (m+1)
    (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at logDetGt iU ⊢
  have h0:0 < depth3 ι κ φ (m+1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hSF8 := fun y => dep101 (p := p) (K := ResGeo.PFC p) y _ h0
  have hDepMem := fun ω j => depDep29 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at hDepMem
  generalize (X (elimInrDep8 _ h0):psIdl (ResGeo.PFC p) (depth3 ι κ φ (m+1) s)) = π at hSF8 hDepMem
  have hBottomEqBy:π ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMem 1 1)
    rw [pow_one] at this
    exact depBd6 (by simpa using hk) this
  refine smIffDep.1 ?_
  rw [smSF6, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE:j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT:π^j*(U-π)^(E-j)*A ∈ smDep5 p (depth3 ι κ φ (m+1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j) (powDep (sub_mem logDetGt hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj':(gg+explBds12 k s)*N < j
  · refine Submodule.mem_sup_right (smIffDep.2 ⟨hOT, hmono p _ _ _ _ _ _
      (fun l _ => ideal2 (.inl ()) l) subset_rfl ?_⟩)
    have e:wittVec2 p (ResGeo.PFC p)
        (evalDep (κ := κ) (s := s) (k := k) (m+1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π^j*(U-π)^(E-j)*A ∈ _
    rw [e, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMem _ j)) ?_) _
    simpa [valLtOne2] using hj'
  · have idx (y:PrSet ι κ φ s → ℤ)
        (e:y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π^j*(U-π)^(E-j)*A ∈ smDep4 (depth3 ι κ φ (m+1) s) (ResGeo.PFC p)
          (wittVec2 p (ResGeo.PFC p) y) (valLtOne2 (univFilter5 κ i)) (2*explBds12 k s*N) := by
      have h1:π ∈ smDep3 p _ _ (valLtOne2 (univFilter5 κ i)) 1 := by
        simpa [valLtOne2, univFilter5] using SigDep.qDep5 (hDepMem (valLtOne2 (univFilter5 κ i)) 1)
      refine powDep7 (SigDep.valNonneg21 _) ?_ ?_ _ _
      · rw [map_sub, hSF8, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have normLePow (g):π^j*(U-π)^(E-j)*A ∈ smSF28 p (depth3 ι κ φ (m+1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (univFilter5 κ i) (2*explBds12 k s))) :=
      smIffDep.2 ⟨hOT, hmono p _ _ _ _ _ _ (fun l _ => ideal2 (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [evalDep]))⟩
    refine Submodule.mem_sup_left (qSF4 (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow g
end ExpBd.DepZM
end
end
end

/- P.M73078 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open scoped BigOperators
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 将Finsupp.weight化为相反数 -/
private theorem finsupp16 {σ:Type} (w:σ → ℕ) (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v:ℤ)) a = -(Finsupp.weight w a:ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
/-- 将Finsupp.weight化为积 -/
private theorem finsupp36 {σ:Type} (c:ℤ) (w:σ → ℕ) (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => c*(w v:ℤ)) a = c*(Finsupp.weight w a:ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
/-- 改写证P属于F -/
private theorem pMem6 {σ K:Type} [CommRing K] (w:σ → ℕ) (P:MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v:ℤ)).F 0 :=
  WVD.mvPIffSupp.2 fun a _ => by rw [finsupp16]; exact neg_nonpos.2 (Int.natCast_nonneg _)
section degrees
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [CommRing K]
omit [Fact (Nat.Prime p)] in
/-- 证明idlEqP保持加法 -/
theorem add111 (ω₁ ω₂:ι → ℝ) (a:ProjH dep) :
    idlEqP p (fun l => ω₁ l+ω₂ l) a = idlEqP p ω₁ a+idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
omit [Fact p.Prime] in
/-- 改写证ev属于Φ.F -/
private theorem depMemFinsupp {S:Type} [CommRing S] [Algebra K S] (Φ:WVD.MulSubgroups S)
    (hK: ∀ c:K, algebraMap K S c ∈ Φ.F 0) (u:inrE dep → ℤ) (z:Pt p ι S)
    (hz: ∀ v:inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a:ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
variable [DecidableEq ι] {n:ℕ}
/-- 将idlEqP化为积 -/
theorem finsupp14 (hn: ∀ l, dep l ≤ n) (T:Finset ι) (a:ProjH dep) :
    idlEqP p (valLtOne2 T) a = Finsupp.weight (dep3 p n T) a*((p:ℝ)/(p:ℝ)^n) := by
  have hp:(p:ℝ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  rw [mul_div_assoc', finsuppEqPow hn T a, mul_div_cancel_right₀ _ hp]
/-- 由单调性证P属于smDep3 -/
private theorem pDep9 (hn: ∀ l, dep l ≤ n) (T:Finset ι) {x:ℕ} {P:psIdl K dep}
    (h:P ∈ (WVD.mvP14 K fun v => -(dep3 p n T v:ℤ)).F (-(x:ℤ))) :
    P ∈ smDep3 p dep K (valLtOne2 T) (x*((p:ℝ)/(p:ℝ)^n)) :=
  depIffSupp3.2 fun b hb => by
    have hb' := WVD.mvPIffSupp.1 h b hb
    rw [finsupp16, neg_le_neg_iff] at hb'
    rw [finsupp14 hn]
    gcongr
    exact_mod_cast hb'
end degrees
section existsMvPolynomialAeval_3
variable (p:ℕ) [Fact p.Prime] {τ:Type} {dep:τ → ℕ} {n:ℕ}
/-- 按定义，将系数写作X值 -/
private theorem evalEqInr2 (l:τ) {j:ℕ} (hj:j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩:inrE dep) := by
  simp [aevalId, hj]
  rfl
/-- 化简证系数为零 -/
private theorem evalEqZero14 (l:τ) {j:ℕ} (hj:dep l ≤ j) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp [aevalId, not_lt.2 hj]
variable [DecidableEq τ]
/-- 整点中F单调 -/
private theorem monotoneDep2 (T:Finset τ) (y:Pt p τ (ResGeo.PFC p)) :
    Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))
/-- P属于F -/
private theorem pMemDep6 (T:Finset τ) (y:Pt p τ (ResGeo.PFC p))
    (P:psIdl (ResGeo.PFC p) dep):P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (pMem6 _ _)
variable [Fintype τ]
/-- 化简验证WVD.AnalyticAtH -/
private theorem depSF14 (l:τ) (hl:dep l = n) (m:ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  simpa [hl] using depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) .univ l m
/-- 用mvPMem2推出WVD.AnalyticAtH -/
private theorem sfGtDep (l:τ) (hl:dep l = n) (m:ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v:inrE dep => -(dep3 p n Finset.univ v:ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj:j < dep l
  · rw [evalEqInr2 p l hj, show -1*(p:ℤ)^j = -(dep3 p n .univ ⟨(l, j), hj⟩:ℤ) by
      simp [dep3, hl]]
    exact WVD.mvPMem2 _ _
  · rw [evalEqZero14 p l (not_lt.1 hj)]; exact zero_mem _
end existsMvPolynomialAeval_3
section split
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s:ℕ}
  (p:ℕ) [Fact p.Prime]
variable (κ n) in
/-- 取expBd99为n -/
def expBd99:Bool × κ → ℕ := fun _ => n
variable (κ) in
/-- 用筛选集定义univFilter59 -/
def univFilter59:Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
/-- 用筛选集定义univFilter70 -/
def univFilter70:Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true
variable (φ n s) in
/-- 按条件分段定义sf117 -/
def sf117 (ρ:κ → MvPolynomial ι ℤ) :
    Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)) := fun toAffPt =>
  if toAffPt.1 then aeval (fun m => aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
/-- 分情形证系数属于F -/
private theorem sfMvP (ρ:κ → MvPolynomial ι ℤ)
    (v:inrE (expBd99 κ n)) :
    (sf117 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (WVD.mvP14 (ResGeo.PFC p) fun w:inrE (depth3 ι κ φ n s) =>
        -(dep3 p n (univFilter29 (ι := ι) (φ := φ) (s := s) κ) w:ℤ)).F
        (-(dep3 p n (univFilter59 κ) v:ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj':j < depth3 ι κ φ n s (.inr (.inl c)) := hj
    have hw:(dep3 p n (univFilter59 κ) ⟨((false, c), j), hj⟩:ℤ) =
        dep3 p n (univFilter29 (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1:(false, c) ∈ univFilter59 κ := by simp [univFilter59]
      have h2:(.inr (.inl c):PrSet ι κ φ s) ∈ univFilter29 κ := by simp [univFilter29]
      simp only [dep3, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (sf117 φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      evalEqInr2 p _ hj']
    exact WVD.mvPMem2 _ _
  · rw [show (dep3 p n (univFilter59 κ) ⟨((true, c), j), hj⟩:ℤ) = 0 by simp [dep3, univFilter59]]
    exact pMem6 _ _
/-- 整数运算证系数属于F -/
private theorem sfMemDep (hn:0 < n) {k:ℕ} (z:ι → ℤ)
    (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (i:Fin s)
    (g:ι → Fin (constFam ι n s k+1)) (v:inrE (expBd99 κ n)) :
    (sf117 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (depth3 ι κ φ n s) (ResGeo.PFC p) n (univFilter5 κ i)
        (wittVec2 p _ (evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(dep3 p n (univFilter70 κ) v:ℤ)) := by
  let y := wittVec2 p (ResGeo.PFC p) (evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (dep3 p n (univFilter70 κ) ⟨((false, c), j), hj⟩:ℤ) = 0 by simp [dep3, univFilter70]]
    exact pMemDep6 p _ _ _
  let subIffAsIdeal := Pt.map (C:ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (depth3 ι κ φ n s)) y
  have hU: ∀ l ∈ univFilter5 κ i, depth3 ι κ φ n s l = n →
      WVD.AnalyticAtH (dep10 (depth3 ι κ φ n s) (ResGeo.PFC p) n (univFilter5 κ i) y) (-1) (n-1)
        (aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) l-subIffAsIdeal l) := fun l hl hd => by
    exact (depMem9 (p := p) (K := ResGeo.PFC p) (dep := depth3 ι κ φ n s) (n := n)
      (univFilter5 κ i) y l (m := n-1) (by rw [hd]; omega)).ofeqA (by simp [hl, hd])
  have hcyAux: ∀ l, subIffAsIdeal l = ((evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l:ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have cont99:aeval (fun m => subIffAsIdeal (.inl m)) (ρ c) = subIffAsIdeal (.inr (.inl c)) := by
    rw [show (fun m => subIffAsIdeal (.inl m)) = wittVec2 p _ fun m =>
      evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => hcyAux (.inl m), ArFm.evalEqEval6, hcyAux]
    rfl
  have hsub := ArFm.evalAux10 (monotoneDep2 p (univFilter5 κ i) y)
    (by norm_num:(-1:ℤ) ≤ 0) (c := fun m => subIffAsIdeal (.inl m))
    (u := fun m => aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) (.inl m))
    (fun m => by rw [hcyAux]; exact ArFm.wittVec34 _)
    (fun m => hU (.inl m) (by simp [univFilter5]) rfl) (ρ c)
  have he:sf117 φ n s p ρ (true, c) = (aeval (fun m => aevalId p (depth3 ι κ φ n s)
      (ResGeo.PFC p) (.inl m)) (ρ c)-aeval (fun m => subIffAsIdeal (.inl m)) (ρ c)) +
      -(aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c))-subIffAsIdeal (.inr (.inl c))) := by
    rw [cont99]; simp only [sf117, ↓reduceIte]; ring
  rw [show -(dep3 p n (univFilter70 κ) ⟨((true, c), j), hj⟩:ℤ) = -1*(p:ℤ)^j by
    simp [dep3, univFilter70, expBd99], he]
  exact (hsub.add (hU _ (by simp [univFilter5]) rfl).exAlgClos) j (by have:j < n := hj; omega)
variable (κ n) in
/-- 用和定义sf53 -/
def sf53:Pt p κ (psIdl (ResGeo.PFC p) (expBd99 κ n)) := fun c =>
  aevalId p (expBd99 κ n) (ResGeo.PFC p) (false, c) +
    aevalId p (expBd99 κ n) (ResGeo.PFC p) (true, c)
/-- 将Finsupp.weight化为权重 -/
theorem finsupp125 (B:ProjH (fun _:κ => n)) (a:ProjH (expBd99 κ n))
    (ha:a ∈ (ev (ResGeo.PFC p) (fun _:κ => n) (sf53 κ n p) (monomial B 1)).support) :
    Finsupp.weight (dep3 p n (.univ:Finset (Bool × κ))) a =
      Finsupp.weight (dep3 p n (.univ:Finset κ)) B := by
  apply le_antisymm
  · have h := depMemFinsupp (dep4 p (expBd99 κ n) (ResGeo.PFC p) n .univ)
      (WVD.mvPMem _) (fun v => (dep3 p n .univ v:ℤ)) (sf53 κ n p) (fun v => by
        rw [show (dep3 p n .univ v:ℤ) = 1*(p:ℤ)^v.1.2 by simp [dep3]]
        exact ((depSF14 p (dep := expBd99 κ n) (false, v.1.1) rfl v.1.2).add
          (depSF14 p (dep := expBd99 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have h := depMemFinsupp
      (WVD.mvP14 (ResGeo.PFC p) fun v:inrE (expBd99 κ n) => -(dep3 p n .univ v:ℤ))
      (WVD.mvPMem _) (fun v => -(dep3 p n .univ v:ℤ)) (sf53 κ n p) (fun v => by
        rw [show -(dep3 p n .univ v:ℤ) = -1*(p:ℤ)^v.1.2 by simp [dep3]]
        exact ((sfGtDep p (dep := expBd99 κ n) (false, v.1.1) rfl v.1.2).add
          (sfGtDep p (dep := expBd99 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [finsupp16, finsupp16, neg_le_neg_iff] at h2
    exact_mod_cast h2
omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
/-- 用外延性，把ev化为sf20 -/
theorem sf52 (ρ:κ → MvPolynomial ι ℤ) (B:ProjH (fun _:κ => n)) :
    ev (ResGeo.PFC p) (expBd99 κ n) (sf117 φ n s p ρ)
        (ev (ResGeo.PFC p) (fun _:κ => n) (sf53 κ n p) (monomial B 1)) =
      sf20 (κ := κ) (φ := φ) (s := s) p n (ev (ResGeo.PFC p) (fun _:κ => n)
        (fun c => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj':j < n := hj
  let σ:psIdl (ResGeo.PFC p) (expBd99 κ n) →+* psIdl (ResGeo.PFC p) (depth3 ι κ φ n s) :=
    (ev (ResGeo.PFC p) (expBd99 κ n) (sf117 φ n s p ρ)).toRingHom
  let ε:psIdl (ResGeo.PFC p) (fun _:ι => n) →+* psIdl (ResGeo.PFC p) (depth3 ι κ φ n s) :=
    (sf20 (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε: ∀ m, WittVector.map ε (aevalId p (fun _:ι => n) (ResGeo.PFC p) m) =
      aevalId p (depth3 ι κ φ n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm:j < n
    · rw [WittVector.map_coeff, evalEqInr2 p (dep := fun _:ι => n) m hjm,
        evalEqInr2 p (dep := depth3 ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [aevalId, hjm, ε, sf20, depth3]
  have htrAux:WittVector.truncate n (WittVector.map σ (sf53 κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ c))) := by
    have hb: ∀ b:Bool, WittVector.truncate n
        (WittVector.map σ (aevalId p (expBd99 κ n) (ResGeo.PFC p) (b, c))) =
        WittVector.truncate n (sf117 φ n s p ρ (b, c)) := fun b =>
      wittVecE2 (dep := expBd99 κ n) (sf117 φ n s p ρ) (b, c)
    rw [ArFm.mvP7, funext hε, sf53, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [sf117]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrAux
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h
/-- 由单调性证ev属于smDep -/
theorem sfDep21 (hn:0 < n) {k:ℕ} (hk:1 ≤ k)
    (ρ:κ → MvPolynomial ι ℤ) (hρ: ∀ c, (ρ c).totalDegree ≤ k) (a:ProjH (expBd99 κ n)) :
    ev (ResGeo.PFC p) (expBd99 κ n) (sf117 φ n s p ρ) (monomial a 1) ∈
      smDep p (depth3 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 .univ) (k*idlEqP p (valLtOne2 .univ) a) := by
  have hm:Monotone (dep4 p (depth3 ι κ φ n s) (ResGeo.PFC p) n .univ).F :=
    WVD.monotoneMvP _
  have hw: ∀ l:PrSet ι κ φ s, depth3 ι κ φ n s l = n → ∀ m, WVD.AnalyticAtH
      (dep4 p _ (ResGeo.PFC p) n .univ) 1 m (aevalId p _ (ResGeo.PFC p) l) :=
    fun l hl m => depSF14 p l hl m
  have hsplit: ∀ toAffPt m, WVD.AnalyticAtH (dep4 p _ (ResGeo.PFC p) n .univ) k m
      (sf117 φ n s p ρ toAffPt) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk:(1:ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := ArFm.totalEval hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change WVD.AnalyticAtH _ _ _ (_-_)
      rw [sub_eq_add_neg]
      exact (hr.ofeqA (by ring)).add hy.exAlgClos
  have h := depMemFinsupp (dep4 p (depth3 ι κ φ n s) (ResGeo.PFC p) n .univ)
    (WVD.mvPMem _)
    (fun v => (k:ℤ)*(dep3 p n .univ v:ℤ)) (sf117 φ n s p ρ) (fun v => by
      rw [show (k:ℤ)*(dep3 p n .univ v:ℤ) = k*(p:ℤ)^v.1.2 by simp [dep3, expBd99]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [finsupp36] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  rw [finsupp14 (nBd19 hn), finsupp14 (dep := expBd99 κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2
/-- 改写证ev属于smDep3 -/
theorem sfDep26 (hn:0 < n) (ρ:κ → MvPolynomial ι ℤ)
    (a:ProjH (expBd99 κ n)) :
    ev (ResGeo.PFC p) (expBd99 κ n) (sf117 φ n s p ρ) (monomial a 1) ∈
      smDep3 p (depth3 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (univFilter29 κ))
        (idlEqP p (valLtOne2 (univFilter59 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) _
    (WVD.mvPMem _)
    _ (sf117 φ n s p ρ) (sfMvP p ρ) a
  rw [finsupp16] at h
  rw [finsupp14 (dep := expBd99 κ n) (fun _ => le_rfl)]
  exact pDep9 (nBd19 hn) _ h
/-- 改写证algIndepEqZero属于smDep3 -/
theorem sfVec3 (hn:0 < n) {k:ℕ} (z:ι → ℤ)
    (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (i:Fin s)
    (g:ι → Fin (constFam ι n s k+1)) (a:ProjH (expBd99 κ n)) :
    algIndepEqZero (depth3 ι κ φ n s) (ResGeo.PFC p)
             (wittVec2 p _ (evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (ResGeo.PFC p) (expBd99 κ n) (sf117 φ n s p ρ) (monomial a 1)) ∈
      smDep3 p (depth3 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (univFilter5 κ i))
        (idlEqP p (valLtOne2 (univFilter70 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) _ (fun _ => pMemDep6 p _ _ _) _
    (sf117 φ n s p ρ)
    (sfMemDep p hn z ρ u i g) a
  rw [finsupp16] at h
  rw [finsupp14 (dep := expBd99 κ n) (fun _ => le_rfl)]
  exact pDep9 (nBd19 hn) _ (AddSubgroup.mem_comap.1 h)
end split
/-- 对l归纳证q属于smSm3 -/
private theorem qMemSubmoduleSubfieldP205 (p:ℕ) [Fact p.Prime] {τ V:Type} [DecidableEq τ]
    (dep:τ → ℕ) (N:ℝ) (y:V → τ → ℤ) (x₀:sm6 (Arithmetic.IhCases τ V)) (l:List (sm6 (Arithmetic.IhCases τ
        V)))
    {q:smDep5 p dep (ResGeo.PFC p) N} (h₀:q ∈ Arithmetic.ConstTuple.smSm3 p dep N y x₀)
    (h: ∀ x ∈ l, q ∈ Arithmetic.ConstTuple.smSm3 p dep N y x) :
    q ∈ Arithmetic.ConstTuple.smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ Arithmetic.ConstTuple.smSm3 p dep N y x ⊓ Arithmetic.ConstTuple.smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩
/-- 逐项，将σ G*A展开为二重和 -/
theorem mulEqSupp6 {τ K S:Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ:MvPolynomial τ K →ₐ[K] S) (G:MvPolynomial τ K) (A:S) (P:(τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G*A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1)*A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1)*A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
/-- 构造CardMvP15所需见证 -/
theorem supLeSupRight2:CardMvP15 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A DA hB hA hBN
  classical
  have hk:1 ≤ k := hn.trans_le hnk
  have hω: ∀ (T:Finset (PrSet ι κ φ s)) l, 0 ≤ valLtOne2 T l := fun T l => by
    unfold valLtOne2; split_ifs <;> norm_num
  have hmodAux: ∀ v l, evalDep (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p:ℤ)^depth3 ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (nBd19 hn l))
  rw [← sf52 p ρ B,
    mulEqSupp6 _ _ A (fun a => explBds12 k s*N < idlEqP p (valLtOne2 (univFilter59 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _:κ => n) (sf53 κ n p) (monomial B 1)
  set σ := ev (ResGeo.PFC p) (expBd99 κ n) (sf117 φ n s p ρ)
  have hdegAux: ∀ a ∈ G.support, idlEqP p (valLtOne2 .univ) a = idlEqP p 1 B := fun a ha => by
    rw [show (1:κ → ℝ) = valLtOne2 .univ from funext fun l => by simp [valLtOne2],
      finsupp14 (dep := expBd99 κ n) (fun _ => le_rfl),
      finsupp14 (dep := fun _:κ => n) (fun _ => le_rfl),
      finsupp125 p B a ha]
  have hOT: ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1)*A ∈
      smDep5 p (depth3 ι κ φ n s) (ResGeo.PFC p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := sfDep21 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha), show (valLtOne2 .univ:PrSet ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [valLtOne2]] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY: ∑ a ∈ G.support.filter (fun a => explBds12 k s*N < idlEqP p (valLtOne2 (univFilter59 κ)) a),
      G.coeff a • σ (monomial a 1)*A ∈
        smDep4 (depth3 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p _ (y' (.inl ())))
          (valLtOne2 (univFilter29 κ)) (explBds12 k s*N) := by
    refine hmono p _ (evalDep (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => hmodAux _ l) subset_rfl ?_
    rw [show wittVec2 p (ResGeo.PFC p) (evalDep (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [wittVec2, evalDep], depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1:σ (monomial a 1) ∈ smDep7 p (depth3 ι κ φ n s) (ResGeo.PFC p)
        (valLtOne2 (univFilter29 κ)) (explBds12 k s*N) :=
      depIffSupp5.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (depIffSupp3.1 (sfDep26 (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mulDep6 h1 (depIffSupp3.2 fun b _ => degNonneg (hω _) b:A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have hspecA: ∀ g:ι → Fin (constFam ι n s k+1),
      ∑ a ∈ G.support.filter (fun a => ¬ explBds12 k s*N < idlEqP p (valLtOne2 (univFilter59 κ)) a),
        G.coeff a • σ (monomial a 1)*A ∈
        smDep4 (depth3 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p _ (y' (.inr (.inr (i, g)))))
          (valLtOne2 (univFilter5 κ i)) (2*explBds12 k s*N) := fun g => by
    refine hmono p _ (evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => hmodAux _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit:idlEqP p (valLtOne2 .univ) a =
        idlEqP p (valLtOne2 (univFilter59 κ)) a+idlEqP p (valLtOne2 (univFilter70 κ)) a := by
      rw [← add111]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [valLtOne2, univFilter59, univFilter70]
    have hE:2*explBds12 k s*N < idlEqP p (valLtOne2 (univFilter70 κ)) a := by
      have := hdegAux a ha1Aux; have := not_lt.1 ha2Aux; linarith
    have h1:σ (monomial a 1) ∈ smDep4 (depth3 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p _ (evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (valLtOne2 (univFilter5 κ i)) (2*explBds12 k s*N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb =>
        hE.trans_le (depIffSupp3.1 (sfVec3 p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (mulDep5 (hω _) h1 A)
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ Arithmetic.ConstTuple.smSm3 p (depth3 ι κ φ n s) N y' (smAr κ n i) ⊔
    Arithmetic.ConstTuple.smSm3 p (depth3 ι κ φ n s) N y' (smAr2 κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine qMemSubmoduleSubfieldP205 p _ N y' _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA g
end ExpBd.DepZM
end
end
end

/- P.M81580 -/
section
section
noncomputable section
namespace ExpBd.DepZM
open APF APF.PPM.WCP MvPolynomial
section Index
variable {ι:Type} [DecidableEq ι] {p:ℕ} [Fact p.Prime] {K:Type} [CommRing K]
/-- 分类，比较valLtOne2在T和T'处 -/
private theorem unfoldExactsLe2 {T T':Finset ι} (h:T ⊆ T') (l:ι):valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]
omit [DecidableEq ι] in
/-- 比较smDep4在ω和ω'处 -/
private theorem smDepBd21 {dep:ι → ℕ} {y:Pt p ι K} {ω ω':ι → ℝ}
    (h: ∀ l, ω l ≤ ω' l) {θ:ℝ}:smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ :=
  fun _ hQ => depIffSupp5.2 fun a ha => (depIffSupp5.1 hQ a ha).trans_le (suppLeSumLe h a)
end Index
/-- 反证比较smDep4的取值 -/
theorem depDep3:PrDep21 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [depE11 fun l hl => wittVecE5 (h l ?_)]
  · exact smDepBd21 (unfoldExactsLe2 hT)
  · by_contra h'
    exact hl (by simp [valLtOne2, h'])
section Span
open WVD
open scoped Polynomial
/-- 归纳证使常数项与0相等 -/
private theorem lamIffSm2 (l M:ℕ) {σ α k:Type} [Field k] [Infinite k]
    {w rk:σ → ℕ} {T:α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT:LocSm2 w rk T)
    (P:MvPolynomial σ k) (N s:ℕ) (hP:P ≠ 0) (hl:P ∈ supported k {v | rk v < l})
    (hN:PolyH w N P) (hs:0 < s) (hM:N ≤ M*s) :
    ∃ H:MvPolynomial σ k, H ≠ 0 ∧ PolyH w (Arithmetic.ConstTuple.arTuple4 l M) H ∧
      ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show PolyH w 0 1 by simpa using PolyH.C (w := w) 0 (1:k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0}:Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc:c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, hEvalEqMap4, hPU, hSphereMem3, hmul⟩ := split w hP hN hs hM
    have hd:P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁:P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using hPU)
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s-1)/2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM':N ≤ 2*M*(s-(s-1)/2) :=
      calc N ≤ M*s := hM
        _ ≤ M*(2*(s-(s-1)/2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastA6, commute56, hs'', latticeConditionM, cast96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 (by omega) hM'
    obtain ⟨H', hHAux, hMulVec, hHHHs⟩ := ih _ R N' s' hR lastA6 commute56 hs'' latticeConditionM
    refine ⟨H*H', mul_ne_zero hH hHAux, hEvalEqMap4.mul hMulVec, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU:constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMem3
      have:constantCoeff (τ H)^r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (cast96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]
end Span
/-- 反证得Q=0 -/
private theorem gEqZero3 (d n M p:ℕ) [Fact p.Prime] (hp:Arithmetic.ConstTuple.arTuple2 d n M < p)
    (K:Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ:ℝ) (Q:psIdl K fun _:Fin d => n)
    (hθ:0 < θ) (hN:N ≤ M*θ) (hQ:Q ∈ smDep p _ K 1 N)
    (hω: ∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic.ConstTuple.arTuple2 d n M) →
      Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ):Q = 0 := by
  by_contra hAevalGtElim
  have hq:(0:ℝ) ≤ (p:ℝ)^n/p := by positivity
  have hNsAux: ⌊N*((p:ℝ)^n/p)⌋₊ ≤ M*(⌊θ*((p:ℝ)^n/p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N*((p:ℝ)^n/p) ≤ M*(θ*((p:ℝ)^n/p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, hEvalEqMap4, hPeriodic2⟩ := lamIffSm2 (n*d) M (WVD.dep37 (p := p) (n := d)
    (k := K)) (rename ArFm.polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArFm.polyMvP3 ArFm.injInr3 (by simpa using h)))
    (ArFm.renameMemSupp Q) (ArFm.renameA hQ) (Nat.succ_pos _) hNsAux
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hp hEvalEqMap4
  refine hH ?_
  rw [ArFm.gEqZero3 hp hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodic2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [ArFm.rename4]
    exact ArFm.rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
/-- 分类证线性组合验证ArFm -/
theorem constTuple:ArFm := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I hI => ?_
  have hdegAux:D p K I Q ∈ smDep p dep K 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind (ω:Fin d → ℤ) (h: ∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic.ConstTuple.arTuple2 d n M) :
      D p K I Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) 1 θ := depIffSupp5.2 fun a ha => by
    have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
    have h2:idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
      suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith
  have h0 := gEqZero3 d n M p hp K _ θ _ hθ hN (ArFm.depMemMul hn powerSeriesCoeff_13 hdegAux)
    fun ω h => ArFm.depMem17 hn ω (hind ω h)
  rw [← ArFm.evalE45 hn z, h0, map_zero]
end ExpBd.DepZM
end
end
end

/- P.M44363 -/
section
namespace Arithmetic.E
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial
open APF.PPM (sm6 UFRep)
/-- 要求AdmRules含zero及adm -/
structure AdmRules (T:FinRules) (Q:ℕ) (J:ℝ) (q:ℕ) (y:T.V → T.ι → ℤ) (e:T.V → T.ι → ℕ):Prop where
  zero:y T.o = 0
  adm: ∀ v l, e v l*Real.log q ≤ (T.τ l-1/T.k)*J ∧ Q*(Arithmetic.intHt (y v l)-e v l*Real.log q) ≤ J
  small: ∀ v ∈ T.small, e v = 0
  wt: ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal: ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q:ℤ) ∣ y r.z f.ϖ ∧
          2*Arithmetic.intHt (y r.z f.ϖ) ≤ (T.τ f.ϖ-1/T.k)*J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
/-- 定义ZMODH -/
def ZMODH {α:Type} (q:ℕ) (m:ℤ) (y:α → ℤ) (e:α → ℕ) (y':α → ℤ):Prop :=
  ∀ l, (q:ℤ)^e l*y' l ≡ y l [ZMOD m]
/-- 要求存在q满足有界条件 -/
def PairwiseIsCoprime (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q:ℕ):Prop :=
  ∀ (J:ℝ) (pl:ℕ → φ → ι) (w:ℕ → φ → ℤ) (g:ℕ → φ → ℕ) (τ:ι → ℝ) (γ:ℕ → ℝ) (M:ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ Arithmetic.intHt (w j f) ≤ J/4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j+1/k ≤ ∑ f, g j f*(Arithmetic.intHt (w j f)/J)) →
    M ≠ 0 → Arithmetic.intHt M ≤ k*J → ∃ q:ℕ, q.Prime ∧ ¬ (q:ℤ) ∣ M ∧ (q:ℝ) ≤ 2*J^10 ∧
    ∀ (y:ι → ℤ) (e:ι → ℕ) (ρ:κ → MvPolynomial ι ℤ),
      (∀ l, e l*Real.log q ≤ τ l*J ∧ Q*(Arithmetic.intHt (y l)-e l*Real.log q) ≤ J) →
      (∀ i, CharZeroH k Q J (ρ i) ∧ aeval (fun l => (y l:ℚ)/(q:ℚ)^e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p:ℕ) (_:Fact p.Prime), ¬ (p:ℤ) ∣ q*M ∧ k < p ∧
        ∀ z, ZMODH q ((p:ℤ)^n) y e z → ConstTuple.NullSF n s k p z ρ (fun j f => X (pl j f)) g τ γ
end Arithmetic.E
end
end

/- P.M58491 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.GcdEqZeroIffDvd
open APF Arithmetic Arithmetic.E MvPolynomial
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k:ℕ}
open Classical in
/-- 逐分支定义ptsAux4 -/
def ptsAux4 (n:ℕ) (y:ι → ℤ) (w:ℕ → φ → ℤ) (ρ:κ → MvPolynomial ι ℤ)
    (pl:ℕ → φ → ι):DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    DepZM.evalDep (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l
open Classical in
/-- 逐分支定义ptsAux5 -/
def ptsAux5 (n:ℕ) (e:ι → ℕ) (pl:ℕ → φ → ι) :
    DepZM.PtsAux ι s (DepZM.constFam ι n s k) → DepZM.PrSet ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end
end ExpBd.GcdEqZeroIffDvd
end
end

/- P.M44798 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open MvPolynomial
/-- 按两类分支定义ExpCarrier3 -/
abbrev ExpCarrier3 (ι φ:Type) (s:ℕ):Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
/-- 按两类分支定义ExpCarrier4 -/
abbrev ExpCarrier4 (κ φ:Type) (s:ℕ):Type := κ ⊕ (Fin s × φ) × Fin 2
section
variable {ι κ φ:Type} {s:ℕ}
/-- 取值为Sum.inr (Sum.inl ()) -/
def inrInl7:ExpCarrier3 ι φ s := Sum.inr (Sum.inl ())
/-- 由Sum.inr构造arFm6 -/
def arFm6 (j:Fin s) (f:φ) (a:Fin 4):ExpCarrier3 ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))
/-- 取explBds26为4*(n+1)*k^2 -/
def explBds26 (n k:ℕ):ℕ := 4*(n+1)*k^2
/-- 取explBds49为1/(40*(k:ℝ)^6) -/
def explBds49 (k:ℕ):ℝ := 1/(40*(k:ℝ)^6)
/-- 取explBds17为1000*k^8 -/
def explBds17 (k:ℕ):ℕ := 1000*k^8
/-- 取expBd33为4*k -/
def expBd33 (k:ℕ):ℕ := 4*k
/-- 用上取整定义explBds20 -/
def explBds20 (n k:ℕ) (τ:ι → ℝ) (l:ι):ℕ := ⌈(explBds26 n k:ℝ)*τ l⌉₊
/-- 用上确界定义suppSup4 -/
def suppSup4 (w:ι → ℕ) (U:MvPolynomial ι ℤ):ℕ := U.support.sup fun a => Finsupp.weight w a
/-- 用系数和定义eval19 -/
def eval19 (w:ι → ℕ) (E:ℕ) (U:MvPolynomial ι ℤ):MvPolynomial (ExpCarrier3 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (inrInl7:ExpCarrier3 ι φ s) (E-Finsupp.weight w a)) (U.coeff a)
/-- 用商定义expBd47 -/
def expBd47 (n k:ℕ):ℝ := (1/(explBds26 n k:ℝ)+explBds49 k)/expBd33 k
/-- 逐分支定义inlInr40 -/
def inlInr40 (n k:ℕ) (τ:ι → ℝ) (u:ℕ → φ → MvPolynomial ι ℤ):ExpCarrier3 ι φ s → ℝ
  | Sum.inl l => explBds20 n k τ l*expBd47 n k
  | Sum.inr (Sum.inl _) => expBd47 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1/(4*(expBd33 k:ℝ)),
      suppSup4 (explBds20 n k τ) (u j f)*expBd47 n k,
      (1/4+explBds49 k)/expBd33 k,
      (1/(explBds26 n k:ℝ)+2*explBds49 k)/expBd33 k]:Fin 4 → ℝ) a
/-- 用商定义explBds37 -/
def explBds37 (k:ℕ) (γ:ℕ → ℝ) (j:ℕ):ℝ := (γ j+1/(2*(k:ℝ)))/expBd33 k
/-- 按条件分段定义inrInl13 -/
def inrInl13 (s:ℕ) (j:ℕ) (f:φ):ExpCarrier3 ι φ s :=
  if h:j < s then arFm6 ⟨j, h⟩ f 0 else inrInl7
/-- 用积定义evalA19 -/
def evalA19 [Fintype φ] (s:ℕ) (z:ι → ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (M:ℤ):ℤ :=
  M * ∏ j:Fin s, ∏ f, eval z (u j f)
/-- 用上取整定义log61 -/
def log61 (n k q:ℕ) (J:ℝ):ℕ := ⌈J/((explBds26 n k:ℝ)*Real.log q)⌉₊
/-- 用对数定义max20 -/
def max20 (q:ℕ) (z:ι → ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (j:ℕ) (f:φ):ℕ :=
  Nat.log q (eval z (u j f)).toNat
/-- 逐分支定义inlInr43 -/
def inlInr43 (n k q:ℕ) (J:ℝ) (z:ι → ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) :
    ExpCarrier3 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q:ℤ)^max20 q z u j f,
      ((q:ℤ)^log61 n k q J*(q:ℤ)^(max20 q z u j f+1)) % eval z (u j f),
      ((q:ℤ)^log61 n k q J*(q:ℤ)^(max20 q z u j f+1) -
        ((q:ℤ)^log61 n k q J*(q:ℤ)^(max20 q z u j f+1)) %
          eval z (u j f))/eval z (u j f)]:Fin 4 → ℤ) a
/-- 逐分支定义inlLog -/
def inlLog (n k q:ℕ) (J:ℝ) (τ:ι → ℝ) (z:ι → ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) :
    ExpCarrier3 ι φ s → ℕ
  | Sum.inl l => log61 n k q J*explBds20 n k τ l
  | Sum.inr (Sum.inl _) => log61 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![max20 q z u j f,
      log61 n k q J*suppSup4 (explBds20 n k τ) (u j f),
      max20 q z u j f+1, log61 n k q J+1]:Fin 4 → ℕ) a
/-- 逐分支定义mvP147 -/
def mvP147 (n k:ℕ) (τ:ι → ℝ) (ρ:κ → MvPolynomial ι ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ):ExpCarrier4 κ φ s → MvPolynomial (ExpCarrier3 ι φ s) ℤ
  | Sum.inl i => eval19 (explBds20 n k τ) (suppSup4 (explBds20 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![eval19 (explBds20 n k τ) (suppSup4 (explBds20 n k τ) (u j f)) (u j f) -
        X (arFm6 j f 0)*X (arFm6 j f 1),
      X (arFm6 j f 2)*X inrInl7+X (arFm6 j f 3)*X (arFm6 j f 0)-1] :
      Fin 2 → MvPolynomial (ExpCarrier3 ι φ s) ℤ) a
end
end ExpBd.IntegerRed
end
end

/- P.M69338 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
section
variable {ι κ φ:Type} {s:ℕ} (p:ℕ) [Fact p.Prime] (K:Type) [CommRing K]
/-- 逐分支定义lexA -/
def lexA (n k:ℕ) (τ:ι → ℝ):ExpCarrier3 ι φ s → ℝ
  | Sum.inl l => explBds20 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0
/-- 以(inrInl7为首项构造inlInr27 -/
def inlInr27 (n:ℕ) (hn:0 < n):inrE (fun _:ExpCarrier3 ι φ s => n) := ⟨(inrInl7, 0), hn⟩
/-- 逐分支定义inlInr45 -/
def inlInr45 (n k:ℕ) (τ:ι → ℝ):ExpCarrier3 ι φ s → ℕ
  | Sum.inl l => explBds20 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0
/-- 用权重定义prodA -/
def prodA (n k:ℕ) (τ:ι → ℝ) (a:ProjH (fun _:ExpCarrier3 ι φ s => n)):ℕ :=
  Finsupp.weight (fun v:inrE (fun _:ExpCarrier3 ι φ s => n) =>
    inlInr45 n k τ v.1.1*p^v.1.2) a
/-- 用系数和定义suppMonomial25 -/
def suppMonomial25 (n k:ℕ) (hn:0 < n) (τ:ι → ℝ) (N:ℕ)
    (F:psIdl K (fun _:ExpCarrier3 ι φ s => n)):psIdl K (fun _:ExpCarrier3 ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a+Finsupp.single (inlInr27 n hn) (N-prodA p n k τ a)) (F.coeff a)
/-- 定义suppMonomial18 -/
def suppMonomial18 (n k:ℕ) (hn:0 < n) (τ:ι → ℝ) (E:ℕ)
    (F:psIdl K (fun _:ExpCarrier3 ι φ s => n)):psIdl K (fun _:ExpCarrier3 ι φ s => n) :=
  suppMonomial25 p K n k hn τ (p^(n-1)*E) F
/-- 由WittVector.mk构造wittVec53 -/
def wittVec53 (n:ℕ):WittVector p (psIdl K (fun _:ExpCarrier3 ι φ s => n)) :=
  WittVector.mk p fun j => if h:0 < j ∧ j < n then X ⟨(inrInl7, j), h.2⟩ else 0
/-- 用有限和定义wittVec48 -/
def wittVec48 (n m:ℕ):WittVector p (psIdl K (fun _:ExpCarrier3 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1:ℤ)^i*((m+i-1).choose i:ℤ):ℤ):WittVector p _) *
    wittVec53 (ι := ι) (φ := φ) (s := s) p K n^i
/-- 由ev构造mvP50 -/
def mvP50 (n k:ℕ) (τ:ι → ℝ) :
    psIdl K (fun _:ι => n) →ₐ[K] psIdl K (fun _:ExpCarrier3 ι φ s => n) :=
  ev K (fun _:ι => n) (fun l =>
    aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l) *
      wittVec48 p K n (explBds20 n k τ l))
/-- 用上取整定义explBds61 -/
def explBds61 (n k:ℕ) (γ:ℕ → ℝ) (j:ℕ):ℕ := ⌈(explBds26 n k:ℝ)*γ j⌉₊ + n*k
/-- 指定变量的代数求值 -/
def sf51 (n:ℕ) (ρ:κ → MvPolynomial ι ℤ) :
    Pt p κ (psIdl (ResGeo.PFC p) fun _:ι => n) :=
  fun i => aeval (aevalId p (fun _:ι => n) (ResGeo.PFC p)) (ρ i)
/-- 用幂定义sf62 -/
def sf62 (n:ℕ) (u:ℕ → φ → MvPolynomial ι ℤ) (g:ℕ → φ → ℕ) :
    ℕ → φ → psIdl (ResGeo.PFC p) fun _:ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))^g j f
/-- 指定变量的代数求值 -/
def sf35 (n k:ℕ) (τ:ι → ℝ) (ρ:κ → MvPolynomial ι ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ExpCarrier4 κ φ s) (psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n) :=
  fun i => aeval (aevalId p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p))
    (mvP147 n k τ ρ u i)
/-- 用幂定义sf72 -/
def sf72 (n:ℕ) (g:ℕ → φ → ℕ) :
    ℕ → φ → psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrInl13 s j f)))^g j f
end
section
variable {ι κ φ:Type} {s:ℕ} (p:ℕ) [Fact p.Prime] (K:Type) [Field K]
/-- 构造子模addMvP2 -/
def addMvP2 (n k:ℕ) (τ:ι → ℝ) (N:ℕ) :
    Submodule K (psIdl K (fun _:ExpCarrier3 ι φ s => n)) :=
  restrictSupport K {a | prodA p n k τ a ≤ N}
/-- 构造子模sm237 -/
def sm237 (n k:ℕ) (τ:ι → ℝ) (N:ℕ) :
    Submodule K (psIdl K (fun _:ExpCarrier3 ι φ s => n)) :=
  restrictSupport K {a | prodA p n k τ a = N}
open Classical in
/-- 指定变量的代数求值 -/
def mvPPoly5 (n:ℕ) (hn:0 < n) :
    psIdl K (fun _:ExpCarrier3 ι φ s => n) →ₐ[K] psIdl K (fun _:ExpCarrier3 ι φ s => n) :=
  aeval fun v => if v = inlInr27 n hn then 1 else X v
/-- 逐分支定义inr10 -/
def inr10:ExpCarrier3 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
/-- 用幂定义inlInr70 -/
def inlInr70 (n:ℕ) (hn:0 < n):psIdl K (fun _:ExpCarrier3 ι φ s => n) :=
  X (inlInr27 n hn)^p^(n-1)
/-- 逐分支定义inrInl34 -/
def inrInl34 (n:ℕ):Pt p (ExpCarrier3 ι φ s) (psIdl K (fun _:ExpCarrier3 ι φ s => n))
  | Sum.inr (Sum.inl _) => 1+wittVec53 p K n
  | l => aevalId p (fun _:ExpCarrier3 ι φ s => n) K l
end
/-- 取expBd44为3*explBds26 n k*k^3 -/
def expBd44 (n k:ℕ):ℕ := 3*explBds26 n k*k^3
end ExpBd.IntegerRed
end
end

/- P.M85002 -/
section
noncomputable section
namespace Arithmetic.WittVan
/-- 推出PrIsCl arIneq∧MvPIsHom -/
theorem facMonic:PrIsCl arIneq ∧ MvPIsHom :=
  detRem
    cardinalLeMvP finIffFg mvPMvP asSumMem leftNeZeroRightNeZeroMul2 idealSubsetSpan hnormHcomapEq mvPPoly6 varHouse prOut
    suppSubalg coeffZero hshiftHcoeff baseEqAddLe wtFinsupp outPr5 pushNot2 dvdTwo hdropHstart polyMvP13
    elimInrPoly amEquiv leNonneg wittSupp hGGHspan evalGtLow algebraicP
/-- 导数理想中有PrIsCl arIneq -/
theorem ar46:PrIsCl arIneq := facMonic.1
/-- 导数理想中有FacMvP p K -/
theorem elim:MvPIsHom := facMonic.2
end Arithmetic.WittVan
end
end
