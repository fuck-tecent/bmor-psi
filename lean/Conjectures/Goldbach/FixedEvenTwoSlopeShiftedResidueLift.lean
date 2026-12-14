import Mathlib

theorem Conjectures.Goldbach.FixedEvenTwoSlopeShiftedResidueLift : (by
  classical
  exact ∀ (a b D j i s n y : ℕ) (N f l : ℤ),
    0 < a → 0 < b → 0 < D → 0 < j → 0 < i → 0 < s → 0 < n → 0 < y →
    let q := a*D*j
    let c := b*n*s
    let A : ℤ := N*((b : ℤ)-a)
    let z : ℤ := (y : ℤ)-(n : ℤ)*s*l
    Nat.Coprime i s → Nat.Coprime b (q*i*s) → Nat.Coprime j (D*i*s) →
    Nat.Coprime n y → Nat.Coprime n (q*i) → Nat.Coprime y (q*s) →
    Nat.Coprime f.natAbs b → (n : ℤ)-y = (q : ℤ)*f →
    (b : ℤ) ∣ (s : ℤ)*l-1 →
    let good := fun U V : ℤ =>
      (c : ℤ) ∣ z*i*U-A*f ∧ (j : ℤ) ∣ (c : ℤ)*D*i*V-N
    let hit := fun x : ℤ =>
      (↑(a*j) : ℤ) ∣ (n : ℤ)*x-N ∧ (↑(a*j) : ℤ) ∣ (y : ℤ)*x-N ∧
      (↑(a*D*i) : ℤ) ∣ (b : ℤ)*n*x-A ∧ (↑(a*D*s) : ℤ) ∣ (b : ℤ)*y*x-A
    (∃ U V, good U V) ∧
    (∀ U V : ℤ, good U V → ∃ μ : ℤ,
      (b : ℤ)*n*μ = A + (q : ℤ)*i*U + (a : ℤ)*D*i*c*V ∧
      ∀ x : ℤ, (hit x ↔ (↑(q*i*s) : ℤ) ∣ x-μ))) := by
  classical
  intro a b D j i s n y N f l ha hb hD hj hi hs hn hy q c A z
    his hbqis hjDis hny hnqi hyqs hfb hny_eq hsl good hit
  have hdvd_cancel : ∀ (u v w : ℤ), IsCoprime u v → u ∣ v * w → u ∣ w := by
    intro u v w ⟨x1, y1, hxy⟩ ⟨k, hk⟩
    refine ⟨x1 * w + y1 * k, ?_⟩
    linear_combination w * hxy.symm + y1 * hk
  have hba : Nat.Coprime b a := hbqis.coprime_dvd_right ⟨D * j * i * s, by dsimp only [q]; ring⟩
  have hbD : Nat.Coprime b D := hbqis.coprime_dvd_right ⟨a * j * i * s, by dsimp only [q]; ring⟩
  have hbj : Nat.Coprime b j := hbqis.coprime_dvd_right ⟨a * D * i * s, by dsimp only [q]; ring⟩
  have hbi : Nat.Coprime b i := hbqis.coprime_dvd_right ⟨q * s, by ring⟩
  have hbs : Nat.Coprime b s := hbqis.coprime_dvd_right ⟨q * i, by ring⟩
  have hbq : Nat.Coprime b q := hbqis.coprime_dvd_right ⟨i * s, by ring⟩
  have hjD : Nat.Coprime j D := hjDis.coprime_dvd_right ⟨i * s, by ring⟩
  have hji : Nat.Coprime j i := hjDis.coprime_dvd_right ⟨D * s, by ring⟩
  have hjs : Nat.Coprime j s := hjDis.coprime_dvd_right ⟨D * i, by ring⟩
  have hna : Nat.Coprime n a := hnqi.coprime_dvd_right ⟨D * j * i, by dsimp only [q]; ring⟩
  have hnD : Nat.Coprime n D := hnqi.coprime_dvd_right ⟨a * j * i, by dsimp only [q]; ring⟩
  have hnj : Nat.Coprime n j := hnqi.coprime_dvd_right ⟨a * D * i, by dsimp only [q]; ring⟩
  have hni : Nat.Coprime n i := hnqi.coprime_dvd_right ⟨q, by ring⟩
  have hya : Nat.Coprime y a := hyqs.coprime_dvd_right ⟨D * j * s, by dsimp only [q]; ring⟩
  have hyD : Nat.Coprime y D := hyqs.coprime_dvd_right ⟨a * j * s, by dsimp only [q]; ring⟩
  have hyj : Nat.Coprime y j := hyqs.coprime_dvd_right ⟨a * D * s, by dsimp only [q]; ring⟩
  have hys : Nat.Coprime y s := hyqs.coprime_dvd_right ⟨q, by ring⟩
  rcases hsl with ⟨r, hr⟩
  have hcop_z_ns : IsCoprime z ((n * s : ℕ) : ℤ) := by
    have hy_ns : Nat.Coprime y (n * s) := hny.symm.mul_right hys
    rcases Nat.isCoprime_iff_coprime.mpr hy_ns with ⟨u1, v1, huv1⟩
    refine ⟨u1, u1 * l + v1, ?_⟩
    dsimp only [z]
    push_cast at huv1 ⊢
    linear_combination huv1
  have hcop_f_b : IsCoprime f (b : ℤ) := by
    have h1 : IsCoprime (f.natAbs : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hfb
    rcases Int.natAbs_eq f with hf | hf
    · rw [hf]; exact h1
    · rw [hf]; exact h1.neg_left
  have hcop_z_b : IsCoprime z (b : ℤ) := by
    have hqf_b : IsCoprime ((q : ℤ) * f) (b : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hbq.symm).mul_left hcop_f_b
    rcases hqf_b.neg_left with ⟨u1, v1, huv1⟩
    have hz_mod_b : z = -((q : ℤ) * f) - (b : ℤ) * ((n : ℤ) * r) := by
      dsimp only [z]
      linear_combination -hny_eq - (n : ℤ) * hr
    refine ⟨u1, u1 * ((n : ℤ) * r) + v1, ?_⟩
    linear_combination huv1 + u1 * hz_mod_b
  have hcop_z_c : IsCoprime z (c : ℤ) := by
    have h1 : IsCoprime z ((b : ℤ) * ((n * s : ℕ) : ℤ)) := hcop_z_b.mul_right hcop_z_ns
    have hc_eq : (c : ℤ) = (b : ℤ) * ((n * s : ℕ) : ℤ) := by dsimp only [c]; push_cast; ring
    rwa [hc_eq]
  have hcop_i_c : IsCoprime (i : ℤ) (c : ℤ) := by
    have hi_c : Nat.Coprime i c := by
      dsimp only [c]
      exact (hbi.symm.mul_right hni.symm).mul_right his
    exact Nat.isCoprime_iff_coprime.mpr hi_c
  have hcop_zi_c : IsCoprime (z * (i : ℤ)) (c : ℤ) := hcop_z_c.mul_left hcop_i_c
  have hcop_cDi_j : IsCoprime ((c : ℤ) * (D : ℤ) * (i : ℤ)) (j : ℤ) := by
    have hc_j : Nat.Coprime c j := by
      dsimp only [c]
      exact (hbj.mul_left hnj).mul_left hjs.symm
    have h1 : Nat.Coprime (c * D * i) j := (hc_j.mul_left hjD.symm).mul_left hji.symm
    have h2 : IsCoprime ((c * D * i : ℕ) : ℤ) (j : ℤ) := Nat.isCoprime_iff_coprime.mpr h1
    push_cast at h2
    exact h2
  have hex : ∃ U V, good U V := by
    rcases hcop_zi_c with ⟨u1, v1, huv1⟩
    rcases hcop_cDi_j with ⟨u2, v2, huv2⟩
    refine ⟨A * f * u1, N * u2, ?_, ?_⟩
    · refine ⟨-(A * f * v1), ?_⟩
      linear_combination A * f * huv1
    · refine ⟨-(N * v2), ?_⟩
      linear_combination N * huv2
  refine ⟨hex, ?_⟩
  intro U V ⟨hU, hV⟩
  rcases hU with ⟨k1, hk1⟩
  rcases hV with ⟨k2, hk2⟩
  let S : ℤ := A + (q : ℤ) * i * U + (a : ℤ) * D * i * c * V
  have hcop_z_bn : IsCoprime z ((b * n : ℕ) : ℤ) := by
    have h1 : IsCoprime z (n : ℤ) := by
      have h2 : IsCoprime z ((n : ℤ) * (s : ℤ)) := by push_cast at hcop_z_ns; exact hcop_z_ns
      exact h2.of_mul_right_left
    have h3 : IsCoprime z ((b : ℤ) * (n : ℤ)) := hcop_z_b.mul_right h1
    push_cast
    exact h3
  have hzS : ((b * n : ℕ) : ℤ) ∣ z * S := by
    refine ⟨-A * r + (s : ℤ) * ((q : ℤ) * k1 + (a : ℤ) * D * i * z * V), ?_⟩
    have hzqf : z + (q : ℤ) * f = -((b : ℤ) * (n : ℤ) * r) := by
      dsimp only [z]
      linear_combination -hny_eq - (n : ℤ) * hr
    dsimp only [S, c] at hk1 ⊢
    push_cast at hk1 ⊢
    linear_combination A * hzqf + (q : ℤ) * hk1
  have hbn_dvd_S : ((b * n : ℕ) : ℤ) ∣ S := hdvd_cancel ((b * n : ℕ) : ℤ) z S hcop_z_bn.symm hzS
  rcases hbn_dvd_S with ⟨μ, hμ_raw⟩
  have hμ : (b : ℤ) * n * μ = A + (q : ℤ) * i * U + (a : ℤ) * D * i * c * V := by
    push_cast at hμ_raw
    dsimp only [S] at hμ_raw
    exact hμ_raw.symm
  refine ⟨μ, hμ, ?_⟩
  have hμ_3 : (↑(a * D * i) : ℤ) ∣ (b : ℤ) * n * μ - A := by
    refine ⟨(j : ℤ) * U + (c : ℤ) * V, ?_⟩
    have hμ' := hμ
    dsimp only [q] at hμ'
    push_cast at hμ' ⊢
    linear_combination hμ'
  have hμ_1 : (↑(a * j) : ℤ) ∣ (n : ℤ) * μ - N := by
    have hmul : (↑(a * j) : ℤ) ∣ (b : ℤ) * ((n : ℤ) * μ - N) := by
      refine ⟨(D : ℤ) * i * U + k2, ?_⟩
      have hμ' := hμ
      dsimp only [q, A] at hμ'
      push_cast at hμ' ⊢
      linear_combination hμ' + (a : ℤ) * hk2
    have hcop_aj_b : IsCoprime (↑(a * j) : ℤ) (b : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hba.symm.mul_left hbj.symm)
    exact hdvd_cancel (↑(a * j) : ℤ) (b : ℤ) ((n : ℤ) * μ - N) hcop_aj_b hmul
  have hμ_2 : (↑(a * j) : ℤ) ∣ (y : ℤ) * μ - N := by
    rcases hμ_1 with ⟨t1, ht1⟩
    refine ⟨t1 - (D : ℤ) * f * μ, ?_⟩
    have hny' := hny_eq
    dsimp only [q] at hny'
    push_cast at ht1 hny' ⊢
    linear_combination ht1 - μ * hny'
  have hμ_4 : (↑(a * D * s) : ℤ) ∣ (b : ℤ) * y * μ - A := by
    refine ⟨(j : ℤ) * ((b : ℤ) * k1 + l * i * U) + (i : ℤ) * y * b * V, ?_⟩
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hn_ne
    have hμ' := hμ
    have hny' := hny_eq
    have hk1' := hk1
    dsimp only [q, c, z] at hμ' hny' hk1'
    push_cast at hμ' hny' hk1' ⊢
    linear_combination (y : ℤ) * hμ' - A * hny' + (a : ℤ) * D * j * hk1'
  have hcop_aj_n : IsCoprime (↑(a * j) : ℤ) (n : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hna.symm.mul_left hnj.symm)
  have hcop_aj_y : IsCoprime (↑(a * j) : ℤ) (y : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hya.symm.mul_left hyj.symm)
  have hcop_aDi_bn : IsCoprime (↑(a * D * i) : ℤ) ((b : ℤ) * n) := by
    have h1 : Nat.Coprime (a * D * i) (b * n) :=
      ((hba.symm.mul_left hbD.symm).mul_left hbi.symm).mul_right
        ((hna.symm.mul_left hnD.symm).mul_left hni.symm)
    have h2 : IsCoprime (↑(a * D * i) : ℤ) (↑(b * n) : ℤ) := Nat.isCoprime_iff_coprime.mpr h1
    push_cast at h2
    exact h2
  have hcop_aDs_by : IsCoprime (↑(a * D * s) : ℤ) ((b : ℤ) * y) := by
    have h1 : Nat.Coprime (a * D * s) (b * y) :=
      ((hba.symm.mul_left hbD.symm).mul_left hbs.symm).mul_right
        ((hya.symm.mul_left hyD.symm).mul_left hys.symm)
    have h2 : IsCoprime (↑(a * D * s) : ℤ) (↑(b * y) : ℤ) := Nat.isCoprime_iff_coprime.mpr h1
    push_cast at h2
    exact h2
  intro x
  dsimp only [hit]
  have h1_iff : (↑(a * j) : ℤ) ∣ (n : ℤ) * x - N ↔ (↑(a * j) : ℤ) ∣ x - μ := by
    have hrew : (n : ℤ) * x - N = (n : ℤ) * (x - μ) + ((n : ℤ) * μ - N) := by ring
    rw [hrew, dvd_add_left hμ_1]
    exact ⟨fun h => hdvd_cancel _ _ _ hcop_aj_n h, fun ⟨k, hk⟩ => ⟨(n : ℤ) * k, by linear_combination (n : ℤ) * hk⟩⟩
  have h2_iff : (↑(a * j) : ℤ) ∣ (y : ℤ) * x - N ↔ (↑(a * j) : ℤ) ∣ x - μ := by
    have hrew : (y : ℤ) * x - N = (y : ℤ) * (x - μ) + ((y : ℤ) * μ - N) := by ring
    rw [hrew, dvd_add_left hμ_2]
    exact ⟨fun h => hdvd_cancel _ _ _ hcop_aj_y h, fun ⟨k, hk⟩ => ⟨(y : ℤ) * k, by linear_combination (y : ℤ) * hk⟩⟩
  have h3_iff : (↑(a * D * i) : ℤ) ∣ (b : ℤ) * n * x - A ↔ (↑(a * D * i) : ℤ) ∣ x - μ := by
    have hrew : (b : ℤ) * n * x - A = ((b : ℤ) * n) * (x - μ) + ((b : ℤ) * n * μ - A) := by ring
    rw [hrew, dvd_add_left hμ_3]
    exact ⟨fun h => hdvd_cancel _ _ _ hcop_aDi_bn h, fun ⟨k, hk⟩ => ⟨(b : ℤ) * n * k, by linear_combination (b : ℤ) * n * hk⟩⟩
  have h4_iff : (↑(a * D * s) : ℤ) ∣ (b : ℤ) * y * x - A ↔ (↑(a * D * s) : ℤ) ∣ x - μ := by
    have hrew : (b : ℤ) * y * x - A = ((b : ℤ) * y) * (x - μ) + ((b : ℤ) * y * μ - A) := by ring
    rw [hrew, dvd_add_left hμ_4]
    exact ⟨fun h => hdvd_cancel _ _ _ hcop_aDs_by h, fun ⟨k, hk⟩ => ⟨(b : ℤ) * y * k, by linear_combination (b : ℤ) * y * hk⟩⟩
  rw [h1_iff, h2_iff, h3_iff, h4_iff]
  constructor
  · rintro ⟨haj, _, haDi, haDs⟩
    rcases haDi with ⟨p1, hp1⟩
    rcases haDs with ⟨p2, hp2⟩
    push_cast at hp1 hp2
    have haD_ne : (a : ℤ) * (D : ℤ) ≠ 0 := by positivity
    have hip1 : (i : ℤ) * p1 = (s : ℤ) * p2 := by
      apply mul_left_cancel₀ haD_ne
      linear_combination hp2 - hp1
    have hsp1 : (s : ℤ) ∣ p1 :=
      hdvd_cancel (s : ℤ) (i : ℤ) p1 (Nat.isCoprime_iff_coprime.mpr his.symm) ⟨p2, hip1⟩
    rcases hsp1 with ⟨p3, rfl⟩
    rcases haj with ⟨p4, hp4⟩
    push_cast at hp4
    have ha_ne : (a : ℤ) ≠ 0 := by omega
    have hDis_p3 : ((D * i * s : ℕ) : ℤ) * p3 = (j : ℤ) * p4 := by
      apply mul_left_cancel₀ ha_ne
      push_cast
      linear_combination hp4 - hp1
    have hjp3 : (j : ℤ) ∣ p3 :=
      hdvd_cancel (j : ℤ) ((D * i * s : ℕ) : ℤ) p3 (Nat.isCoprime_iff_coprime.mpr hjDis) ⟨p4, hDis_p3⟩
    rcases hjp3 with ⟨p5, rfl⟩
    refine ⟨p5, ?_⟩
    dsimp only [q]
    push_cast
    linear_combination hp1
  · intro ⟨p5, hp5⟩
    dsimp only [q] at hp5
    push_cast at hp5 ⊢
    refine ⟨⟨(D : ℤ) * i * s * p5, by linear_combination hp5⟩,
      ⟨(D : ℤ) * i * s * p5, by linear_combination hp5⟩,
      ⟨(j : ℤ) * s * p5, by linear_combination hp5⟩,
      ⟨(j : ℤ) * i * p5, by linear_combination hp5⟩⟩
