import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Muestras

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Patrones.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Comprobación de las bandas y la prioridad de las seis selecciones. -/
open Particion592.Cronologia
namespace Particion592.Rangos
universe w


theorem suficiente_x1 : Suficiente primero 10 0 (pedido1 x1) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 3 false (separar 2 false (separar 1 true (separar 1 true (varias 1) (separar 1 true (varias 1) (varias 1))) (varias 1)) (varias 1)) (separar 2 false (varias 1) (separar 1 true (varias 1) (separar 1 true (separar 1 true (varias 1) (varias 1)) (varias 1))))).acepta v at h
  obtain ⟨l0,z0,d0,rfl,h0a,h0b,b0,_⟩ :=
    desunir h (by decide) (by decide)
  obtain ⟨l1,z1,d1,rfl,h1a,h1b,b1,_⟩ :=
    desunir h0a (by decide) (by decide)
  obtain ⟨l2,z2,d2,rfl,h2a,h2b,b2,r2⟩ :=
    desunir h1a (by decide) (by decide)
  obtain ⟨l3,z3,d3,rfl,h3a,h3b,b3,r3⟩ :=
    desunir h2a (by decide) (by decide)
  obtain rfl := una_corte h3a
  obtain ⟨l5,z5,d5,rfl,h5a,h5b,b5,r5⟩ :=
    desunir h3b (by decide) (by decide)
  obtain rfl := una_corte h5a
  obtain rfl := una_corte h5b
  have p5 := r5 rfl
  have p3 := r3 rfl
  obtain rfl := una_corte h2b
  have p2 := r2 rfl
  obtain rfl := una_corte h1b
  obtain ⟨l10,z10,d10,rfl,h10a,h10b,b10,_⟩ :=
    desunir h0b (by decide) (by decide)
  obtain rfl := una_corte h10a
  obtain ⟨l12,z12,d12,rfl,h12a,h12b,b12,r12⟩ :=
    desunir h10b (by decide) (by decide)
  obtain rfl := una_corte h12a
  obtain ⟨l14,z14,d14,rfl,h14a,h14b,b14,r14⟩ :=
    desunir h12b (by decide) (by decide)
  obtain ⟨l15,z15,d15,rfl,h15a,h15b,b15,r15⟩ :=
    desunir h14a (by decide) (by decide)
  obtain rfl := una_corte h15a
  obtain rfl := una_corte h15b
  have p15 := r15 rfl
  obtain rfl := una_corte h14b
  have p14 := r14 rfl
  have p12 := r12 rfl
  simp [prioridad] at p5 p3 p2 p15 p14 p12
  simp [Coincide,nivelesPar,ordenPar,pos,primero,Patron.banda,leer,List.range_succ]
  omega

theorem suficiente_y1 : Suficiente primero 10 1 (pedido1 y1) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 2 false (varias 1) (separar 2 false (separar 1 true (separar 1 true (separar 1 true (varias 1) (varias 1)) (varias 1)) (separar 1 true (varias 1) (separar 1 true (varias 1) (separar 1 true (varias 1) (varias 1))))) (varias 1))).acepta v at h
  obtain ⟨l0,z0,d0,rfl,h0a,h0b,b0,_⟩ :=
    desunir h (by decide) (by decide)
  obtain rfl := una_corte h0a
  obtain ⟨l2,z2,d2,rfl,h2a,h2b,b2,_⟩ :=
    desunir h0b (by decide) (by decide)
  obtain ⟨l3,z3,d3,rfl,h3a,h3b,b3,r3⟩ :=
    desunir h2a (by decide) (by decide)
  obtain ⟨l4,z4,d4,rfl,h4a,h4b,b4,r4⟩ :=
    desunir h3a (by decide) (by decide)
  obtain ⟨l5,z5,d5,rfl,h5a,h5b,b5,r5⟩ :=
    desunir h4a (by decide) (by decide)
  obtain rfl := una_corte h5a
  obtain rfl := una_corte h5b
  have p5 := r5 rfl
  obtain rfl := una_corte h4b
  have p4 := r4 rfl
  obtain ⟨l9,z9,d9,rfl,h9a,h9b,b9,r9⟩ :=
    desunir h3b (by decide) (by decide)
  obtain rfl := una_corte h9a
  obtain ⟨l11,z11,d11,rfl,h11a,h11b,b11,r11⟩ :=
    desunir h9b (by decide) (by decide)
  obtain rfl := una_corte h11a
  obtain ⟨l13,z13,d13,rfl,h13a,h13b,b13,r13⟩ :=
    desunir h11b (by decide) (by decide)
  obtain rfl := una_corte h13a
  obtain rfl := una_corte h13b
  have p13 := r13 rfl
  have p11 := r11 rfl
  have p9 := r9 rfl
  have p3 := r3 rfl
  obtain rfl := una_corte h2b
  simp [prioridad] at p5 p4 p13 p11 p9 p3
  simp [Coincide,nivelesPar,ordenPar,pos,primero,Patron.banda,leer,List.range_succ]
  omega

theorem suficiente_x2 : Suficiente segundo 9 0 (pedido2 x2) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 3 false (separar 2 true (varias 3) (varias 1)) (separar 3 false (varias 1) (separar 2 true (varias 1) (varias 3)))).acepta v at h
  obtain ⟨l0,z0,d0,rfl,h0a,h0b,b0,_⟩ :=
    desunir h (by decide) (by decide)
  obtain ⟨l1,z1,d1,rfl,h1a,h1b,b1,r1⟩ :=
    desunir h0a (by decide) (by decide)
  obtain ⟨v2a,v2b,rfl,b2a,b2b⟩ := tres_cortes h1a
  obtain rfl := una_corte h1b
  have p1 := r1 rfl
  obtain ⟨l4,z4,d4,rfl,h4a,h4b,b4,_⟩ :=
    desunir h0b (by decide) (by decide)
  obtain rfl := una_corte h4a
  obtain ⟨l6,z6,d6,rfl,h6a,h6b,b6,r6⟩ :=
    desunir h4b (by decide) (by decide)
  obtain rfl := una_corte h6a
  obtain ⟨v8a,v8b,rfl,b8a,b8b⟩ := tres_cortes h6b
  have p6 := r6 rfl
  simp [prioridad] at p1 p6
  simp [Coincide,nivelesPar,ordenPar,pos,segundo,Patron.banda,leer,List.range_succ]
  omega

theorem suficiente_y2 : Suficiente segundo 9 1 (pedido2 y2) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 2 true (separar 2 true (separar 2 true (varias 1) (varias 1)) (varias 2)) (separar 2 true (varias 2) (separar 2 true (varias 1) (varias 1)))).acepta v at h
  obtain ⟨l0,z0,d0,rfl,h0a,h0b,b0,r0⟩ :=
    desunir h (by decide) (by decide)
  obtain ⟨l1,z1,d1,rfl,h1a,h1b,b1,r1⟩ :=
    desunir h0a (by decide) (by decide)
  obtain ⟨l2,z2,d2,rfl,h2a,h2b,b2,r2⟩ :=
    desunir h1a (by decide) (by decide)
  obtain rfl := una_corte h2a
  obtain rfl := una_corte h2b
  have p2 := r2 rfl
  obtain ⟨v5,rfl,b5⟩ := dos_cortes h1b
  have p1 := r1 rfl
  obtain ⟨l6,z6,d6,rfl,h6a,h6b,b6,r6⟩ :=
    desunir h0b (by decide) (by decide)
  obtain ⟨v7,rfl,b7⟩ := dos_cortes h6a
  obtain ⟨l8,z8,d8,rfl,h8a,h8b,b8,r8⟩ :=
    desunir h6b (by decide) (by decide)
  obtain rfl := una_corte h8a
  obtain rfl := una_corte h8b
  have p8 := r8 rfl
  have p6 := r6 rfl
  have p0 := r0 rfl
  simp [prioridad] at p2 p1 p8 p6 p0
  simp [Coincide,nivelesPar,ordenPar,pos,segundo,Patron.banda,leer,List.range_succ]
  omega

theorem suficiente_x3 : Suficiente tercero 16 0 (pedido3 x3) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 3 true (separar 3 true (varias 3) (varias 2)) (separar 3 true (varias 1) (separar 3 true (separar 3 true (separar 3 true (separar 2 false (varias 1) (separar 2 false (varias 3) (varias 1))) (varias 1)) (varias 1)) (varias 3)))).acepta v at h
  obtain ⟨l0,z0,d0,rfl,h0a,h0b,b0,r0⟩ :=
    desunir h (by decide) (by decide)
  obtain ⟨l1,z1,d1,rfl,h1a,h1b,b1,r1⟩ :=
    desunir h0a (by decide) (by decide)
  obtain ⟨v2a,v2b,rfl,b2a,b2b⟩ := tres_cortes h1a
  obtain ⟨v3,rfl,b3⟩ := dos_cortes h1b
  have p1 := r1 rfl
  obtain ⟨l4,z4,d4,rfl,h4a,h4b,b4,r4⟩ :=
    desunir h0b (by decide) (by decide)
  obtain rfl := una_corte h4a
  obtain ⟨l6,z6,d6,rfl,h6a,h6b,b6,r6⟩ :=
    desunir h4b (by decide) (by decide)
  obtain ⟨l7,z7,d7,rfl,h7a,h7b,b7,r7⟩ :=
    desunir h6a (by decide) (by decide)
  obtain ⟨l8,z8,d8,rfl,h8a,h8b,b8,r8⟩ :=
    desunir h7a (by decide) (by decide)
  obtain ⟨l9,z9,d9,rfl,h9a,h9b,b9,_⟩ :=
    desunir h8a (by decide) (by decide)
  obtain rfl := una_corte h9a
  obtain ⟨l11,z11,d11,rfl,h11a,h11b,b11,_⟩ :=
    desunir h9b (by decide) (by decide)
  obtain ⟨v12a,v12b,rfl,b12a,b12b⟩ := tres_cortes h11a
  obtain rfl := una_corte h11b
  obtain rfl := una_corte h8b
  have p8 := r8 rfl
  obtain rfl := una_corte h7b
  have p7 := r7 rfl
  obtain ⟨v16a,v16b,rfl,b16a,b16b⟩ := tres_cortes h6b
  have p6 := r6 rfl
  have p4 := r4 rfl
  have p0 := r0 rfl
  simp [prioridad] at p1 p8 p7 p6 p4 p0
  simp [Coincide,nivelesPar,ordenPar,pos,tercero,Patron.banda,leer,List.range_succ]
  omega

theorem suficiente_y3 : Suficiente tercero 16 1 (pedido3 y3) := by
  refine ⟨by decide,?_⟩
  intro v h
  change (separar 3 true (separar 3 true (separar 2 false (varias 2) (separar 2 false (varias 1) (separar 2 false (varias 1) (separar 2 false (varias 1) (separar 2 false (varias 1) (varias 1)))))) (varias 1)) (separar 2 false (varias 1) (separar 2 false (varias 2) (separar 2 false (varias 2) (varias 2))))).acepta v at h
  obtain ⟨l0,z0,d0,rfl,h0a,h0b,b0,r0⟩ :=
    desunir h (by decide) (by decide)
  obtain ⟨l1,z1,d1,rfl,h1a,h1b,b1,r1⟩ :=
    desunir h0a (by decide) (by decide)
  obtain ⟨l2,z2,d2,rfl,h2a,h2b,b2,_⟩ :=
    desunir h1a (by decide) (by decide)
  obtain ⟨v3,rfl,b3⟩ := dos_cortes h2a
  obtain ⟨l4,z4,d4,rfl,h4a,h4b,b4,_⟩ :=
    desunir h2b (by decide) (by decide)
  obtain rfl := una_corte h4a
  obtain ⟨l6,z6,d6,rfl,h6a,h6b,b6,_⟩ :=
    desunir h4b (by decide) (by decide)
  obtain rfl := una_corte h6a
  obtain ⟨l8,z8,d8,rfl,h8a,h8b,b8,_⟩ :=
    desunir h6b (by decide) (by decide)
  obtain rfl := una_corte h8a
  obtain ⟨l10,z10,d10,rfl,h10a,h10b,b10,_⟩ :=
    desunir h8b (by decide) (by decide)
  obtain rfl := una_corte h10a
  obtain rfl := una_corte h10b
  obtain rfl := una_corte h1b
  have p1 := r1 rfl
  obtain ⟨l14,z14,d14,rfl,h14a,h14b,b14,_⟩ :=
    desunir h0b (by decide) (by decide)
  obtain rfl := una_corte h14a
  obtain ⟨l16,z16,d16,rfl,h16a,h16b,b16,_⟩ :=
    desunir h14b (by decide) (by decide)
  obtain ⟨v17,rfl,b17⟩ := dos_cortes h16a
  obtain ⟨l18,z18,d18,rfl,h18a,h18b,b18,_⟩ :=
    desunir h16b (by decide) (by decide)
  obtain ⟨v19,rfl,b19⟩ := dos_cortes h18a
  obtain ⟨v20,rfl,b20⟩ := dos_cortes h18b
  have p0 := r0 rfl
  simp [prioridad] at p1 p0
  simp [Coincide,nivelesPar,ordenPar,pos,tercero,Patron.banda,leer,List.range_succ]
  omega

end Particion592.Rangos
