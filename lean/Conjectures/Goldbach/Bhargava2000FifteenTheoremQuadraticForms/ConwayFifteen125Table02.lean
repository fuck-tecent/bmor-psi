import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125TableCore

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 2000000 in
private def small02 (k n : ℕ) : Option (Fin 4 → ℤ) :=
  match k, n with
  | 1, 15 => some ![(0 : ℤ), (-1 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 2, 10 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 2, 15 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 2, 65 => some ![(1 : ℤ), (-1 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 2, 90 => some ![(2 : ℤ), (-1 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 2, 110 => some ![(2 : ℤ), (-2 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 2, 115 => some ![(3 : ℤ), (-2 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 2, 210 => some ![(0 : ℤ), (0 : ℤ), (4 : ℤ), (-13 : ℤ)]
  | 2, 310 => some ![(0 : ℤ), (-1 : ℤ), (6 : ℤ), (-16 : ℤ)]
  | 2, 410 => some ![(0 : ℤ), (-3 : ℤ), (8 : ℤ), (-18 : ℤ)]
  | 3, 10 => some ![(1 : ℤ), (0 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 3, 15 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 3, 35 => some ![(0 : ℤ), (-2 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 3, 65 => some ![(3 : ℤ), (-2 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 3, 90 => some ![(1 : ℤ), (-2 : ℤ), (3 : ℤ), (-6 : ℤ)]
  | 3, 115 => some ![(2 : ℤ), (0 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 3, 135 => some ![(3 : ℤ), (-3 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 3, 165 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 3, 190 => some ![(3 : ℤ), (-1 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 3, 215 => some ![(2 : ℤ), (-4 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 3, 235 => some ![(6 : ℤ), (-2 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 3, 335 => some ![(0 : ℤ), (-3 : ℤ), (5 : ℤ), (-12 : ℤ)]
  | 3, 435 => some ![(0 : ℤ), (-1 : ℤ), (5 : ℤ), (-14 : ℤ)]
  | 3, 535 => some ![(2 : ℤ), (-7 : ℤ), (5 : ℤ), (-14 : ℤ)]
  | 3, 635 => some ![(3 : ℤ), (-5 : ℤ), (8 : ℤ), (-16 : ℤ)]
  | 3, 735 => some ![(2 : ℤ), (-3 : ℤ), (7 : ℤ), (-18 : ℤ)]
  | 3, 835 => some ![(2 : ℤ), (-2 : ℤ), (10 : ℤ), (-19 : ℤ)]
  | 4, 10 => some ![(2 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 4, 15 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 4, 35 => some ![(2 : ℤ), (-1 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 4, 65 => some ![(2 : ℤ), (-2 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 4, 90 => some ![(6 : ℤ), (-1 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 4, 115 => some ![(1 : ℤ), (-5 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 4, 165 => some ![(0 : ℤ), (-2 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 4, 190 => some ![(1 : ℤ), (-4 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 4, 215 => some ![(1 : ℤ), (-1 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 4, 265 => some ![(2 : ℤ), (0 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 4, 290 => some ![(0 : ℤ), (-3 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 4, 315 => some ![(2 : ℤ), (-5 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 5, 10 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 5, 15 => some ![(1 : ℤ), (-2 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 5, 35 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 5, 65 => some ![(3 : ℤ), (-3 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 5, 85 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 5, 90 => some ![(2 : ℤ), (-3 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 5, 115 => some ![(1 : ℤ), (-3 : ℤ), (4 : ℤ), (-4 : ℤ)]
  | 5, 165 => some ![(2 : ℤ), (-2 : ℤ), (3 : ℤ), (-6 : ℤ)]
  | 5, 185 => some ![(1 : ℤ), (-4 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 5, 190 => some ![(6 : ℤ), (-1 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 5, 215 => some ![(1 : ℤ), (-2 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 5, 265 => some ![(3 : ℤ), (-5 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 5, 285 => some ![(1 : ℤ), (-2 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 5, 290 => some ![(0 : ℤ), (-3 : ℤ), (4 : ℤ), (-8 : ℤ)]
  | 5, 315 => some ![(2 : ℤ), (-3 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 5, 365 => some ![(2 : ℤ), (-2 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 5, 385 => some ![(0 : ℤ), (-4 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 5, 390 => some ![(4 : ℤ), (-4 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 5, 415 => some ![(1 : ℤ), (-6 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 5, 485 => some ![(2 : ℤ), (-8 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 5, 585 => some ![(2 : ℤ), (-6 : ℤ), (4 : ℤ), (-11 : ℤ)]
  | 5, 685 => some ![(1 : ℤ), (-6 : ℤ), (6 : ℤ), (-12 : ℤ)]
  | 5, 785 => some ![(0 : ℤ), (-6 : ℤ), (6 : ℤ), (-13 : ℤ)]
  | 5, 885 => some ![(1 : ℤ), (-4 : ℤ), (8 : ℤ), (-14 : ℤ)]
  | 5, 985 => some ![(0 : ℤ), (-8 : ℤ), (3 : ℤ), (-14 : ℤ)]
  | 5, 1085 => some ![(1 : ℤ), (-2 : ℤ), (6 : ℤ), (-16 : ℤ)]
  | 5, 1185 => some ![(3 : ℤ), (-6 : ℤ), (4 : ℤ), (-16 : ℤ)]
  | 5, 1285 => some ![(0 : ℤ), (-4 : ℤ), (4 : ℤ), (-17 : ℤ)]
  | 5, 1385 => some ![(3 : ℤ), (-2 : ℤ), (6 : ℤ), (-18 : ℤ)]
  | 5, 1485 => some ![(1 : ℤ), (-6 : ℤ), (4 : ℤ), (-18 : ℤ)]
  | 5, 1585 => some ![(3 : ℤ), (-5 : ℤ), (9 : ℤ), (-19 : ℤ)]
  | 6, 10 => some ![(1 : ℤ), (-1 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 6, 15 => some ![(1 : ℤ), (-2 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 6, 35 => some ![(3 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 6, 65 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 6, 85 => some ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 6, 90 => some ![(2 : ℤ), (-1 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 6, 110 => some ![(3 : ℤ), (-2 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 6, 115 => some ![(1 : ℤ), (-3 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 6, 165 => some ![(3 : ℤ), (-6 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 6, 190 => some ![(0 : ℤ), (-1 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 6, 210 => some ![(2 : ℤ), (-3 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 6, 215 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 6, 265 => some ![(1 : ℤ), (-1 : ℤ), (4 : ℤ), (-7 : ℤ)]
  | 6, 290 => some ![(0 : ℤ), (-4 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 6, 310 => some ![(4 : ℤ), (-4 : ℤ), (4 : ℤ), (-7 : ℤ)]
  | 6, 315 => some ![(5 : ℤ), (-4 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 6, 365 => some ![(0 : ℤ), (-4 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 6, 390 => some ![(0 : ℤ), (-5 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 6, 410 => some ![(6 : ℤ), (-1 : ℤ), (6 : ℤ), (-8 : ℤ)]
  | 6, 415 => some ![(5 : ℤ), (-5 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 6, 465 => some ![(5 : ℤ), (-3 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 6, 490 => some ![(3 : ℤ), (-5 : ℤ), (5 : ℤ), (-9 : ℤ)]
  | 6, 510 => some ![(2 : ℤ), (-6 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 6, 515 => some ![(3 : ℤ), (-6 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 6, 610 => some ![(5 : ℤ), (-9 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 6, 710 => some ![(6 : ℤ), (-4 : ℤ), (6 : ℤ), (-11 : ℤ)]
  | 6, 810 => some ![(2 : ℤ), (-5 : ℤ), (6 : ℤ), (-12 : ℤ)]
  | 6, 910 => some ![(4 : ℤ), (-2 : ℤ), (4 : ℤ), (-13 : ℤ)]
  | 6, 1010 => some ![(0 : ℤ), (-8 : ℤ), (6 : ℤ), (-13 : ℤ)]
  | 6, 1110 => some ![(3 : ℤ), (-6 : ℤ), (7 : ℤ), (-14 : ℤ)]
  | 6, 1210 => some ![(4 : ℤ), (-9 : ℤ), (4 : ℤ), (-14 : ℤ)]
  | 6, 1310 => some ![(1 : ℤ), (-12 : ℤ), (5 : ℤ), (-14 : ℤ)]
  | 6, 1410 => some ![(0 : ℤ), (-5 : ℤ), (4 : ℤ), (-16 : ℤ)]
  | 6, 1510 => some ![(2 : ℤ), (0 : ℤ), (6 : ℤ), (-17 : ℤ)]
  | 6, 1610 => some ![(3 : ℤ), (-7 : ℤ), (7 : ℤ), (-17 : ℤ)]
  | 6, 1710 => some ![(0 : ℤ), (-3 : ℤ), (6 : ℤ), (-18 : ℤ)]
  | 6, 1810 => some ![(6 : ℤ), (-5 : ℤ), (10 : ℤ), (-18 : ℤ)]
  | 6, 1910 => some ![(0 : ℤ), (-4 : ℤ), (8 : ℤ), (-19 : ℤ)]
  | 6, 2010 => some ![(2 : ℤ), (-8 : ℤ), (8 : ℤ), (-19 : ℤ)]
  | 7, 10 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 7, 15 => some ![(0 : ℤ), (-2 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 7, 35 => some ![(1 : ℤ), (-1 : ℤ), (2 : ℤ), (-2 : ℤ)]
  | 7, 65 => some ![(1 : ℤ), (-2 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 7, 85 => some ![(2 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 7, 90 => some ![(3 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 7, 110 => some ![(1 : ℤ), (-2 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 7, 115 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 7, 135 => some ![(4 : ℤ), (-3 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 7, 165 => some ![(0 : ℤ), (-4 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 7, 190 => some ![(3 : ℤ), (-6 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 7, 215 => some ![(4 : ℤ), (-7 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 7, 235 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 7, 265 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-6 : ℤ)]
  | 7, 290 => some ![(4 : ℤ), (-5 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 7, 315 => some ![(0 : ℤ), (-2 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 7, 335 => some ![(4 : ℤ), (-2 : ℤ), (4 : ℤ), (-7 : ℤ)]
  | 7, 365 => some ![(2 : ℤ), (-5 : ℤ), (4 : ℤ), (-7 : ℤ)]
  | 7, 390 => some ![(6 : ℤ), (-5 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 7, 415 => some ![(0 : ℤ), (-3 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 7, 435 => some ![(2 : ℤ), (-3 : ℤ), (5 : ℤ), (-8 : ℤ)]
  | 7, 465 => some ![(6 : ℤ), (-4 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 7, 490 => some ![(6 : ℤ), (-5 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 7, 515 => some ![(2 : ℤ), (-2 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 7, 535 => some ![(0 : ℤ), (-4 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 7, 565 => some ![(0 : ℤ), (-5 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 7, 590 => some ![(2 : ℤ), (-5 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 7, 615 => some ![(4 : ℤ), (-4 : ℤ), (0 : ℤ), (-9 : ℤ)]
  | 7, 635 => some ![(2 : ℤ), (-8 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 7, 735 => some ![(2 : ℤ), (-10 : ℤ), (6 : ℤ), (-9 : ℤ)]
  | 7, 835 => some ![(0 : ℤ), (-6 : ℤ), (6 : ℤ), (-11 : ℤ)]
  | 7, 935 => some ![(0 : ℤ), (-3 : ℤ), (7 : ℤ), (-12 : ℤ)]
  | 7, 1035 => some ![(2 : ℤ), (-5 : ℤ), (9 : ℤ), (-12 : ℤ)]
  | 7, 1135 => some ![(2 : ℤ), (-4 : ℤ), (2 : ℤ), (-13 : ℤ)]
  | 7, 1235 => some ![(0 : ℤ), (-3 : ℤ), (5 : ℤ), (-14 : ℤ)]
  | 7, 1335 => some ![(3 : ℤ), (-7 : ℤ), (4 : ℤ), (-14 : ℤ)]
  | 7, 1435 => some ![(0 : ℤ), (-9 : ℤ), (9 : ℤ), (-14 : ℤ)]
  | 7, 1535 => some ![(7 : ℤ), (-11 : ℤ), (8 : ℤ), (-14 : ℤ)]
  | 7, 1635 => some ![(1 : ℤ), (-3 : ℤ), (4 : ℤ), (-16 : ℤ)]
  | 7, 1735 => some ![(7 : ℤ), (-7 : ℤ), (6 : ℤ), (-16 : ℤ)]
  | 7, 1835 => some ![(2 : ℤ), (-4 : ℤ), (8 : ℤ), (-17 : ℤ)]
  | 7, 1935 => some ![(8 : ℤ), (-6 : ℤ), (8 : ℤ), (-17 : ℤ)]
  | 7, 2035 => some ![(1 : ℤ), (-3 : ℤ), (6 : ℤ), (-18 : ℤ)]
  | 7, 2135 => some ![(2 : ℤ), (-7 : ℤ), (5 : ℤ), (-18 : ℤ)]
  | 7, 2235 => some ![(8 : ℤ), (-9 : ℤ), (7 : ℤ), (-18 : ℤ)]
  | 7, 2335 => some ![(0 : ℤ), (-4 : ℤ), (4 : ℤ), (-19 : ℤ)]
  | 7, 2435 => some ![(1 : ℤ), (-9 : ℤ), (5 : ℤ), (-19 : ℤ)]
  | 8, 10 => some ![(0 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 8, 15 => some ![(2 : ℤ), (-1 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 8, 35 => some ![(1 : ℤ), (-1 : ℤ), (0 : ℤ), (-2 : ℤ)]
  | 8, 65 => some ![(0 : ℤ), (0 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 8, 85 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-3 : ℤ)]
  | 8, 90 => some ![(0 : ℤ), (-3 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 8, 110 => some ![(6 : ℤ), (-1 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 8, 115 => some ![(0 : ℤ), (-5 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 8, 135 => some ![(0 : ℤ), (-3 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 8, 165 => some ![(4 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 8, 190 => some ![(1 : ℤ), (-6 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 8, 215 => some ![(0 : ℤ), (-7 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 8, 265 => some ![(2 : ℤ), (0 : ℤ), (3 : ℤ), (-6 : ℤ)]
  | 8, 290 => some ![(0 : ℤ), (-3 : ℤ), (4 : ℤ), (-6 : ℤ)]
  | 8, 315 => some ![(2 : ℤ), (-5 : ℤ), (3 : ℤ), (-6 : ℤ)]
  | 8, 365 => some ![(1 : ℤ), (-2 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 8, 390 => some ![(4 : ℤ), (-3 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 8, 415 => some ![(3 : ℤ), (-5 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 8, 465 => some ![(2 : ℤ), (0 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 8, 490 => some ![(2 : ℤ), (-3 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 8, 515 => some ![(2 : ℤ), (-5 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 8, 565 => some ![(5 : ℤ), (-6 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 8, 590 => some ![(2 : ℤ), (-1 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 8, 615 => some ![(1 : ℤ), (-3 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 8, 665 => some ![(3 : ℤ), (-6 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 8, 690 => some ![(1 : ℤ), (-6 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 8, 715 => some ![(0 : ℤ), (-7 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 9, 10 => some ![(1 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 9, 15 => some ![(2 : ℤ), (-1 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 9, 35 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 9, 65 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-2 : ℤ)]
  | 9, 85 => some ![(0 : ℤ), (-2 : ℤ), (2 : ℤ), (-3 : ℤ)]
  | 9, 90 => some ![(1 : ℤ), (-2 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 9, 110 => some ![(2 : ℤ), (-4 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 9, 115 => some ![(3 : ℤ), (-4 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 9, 135 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 9, 165 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 9, 185 => some ![(3 : ℤ), (-4 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 9, 190 => some ![(5 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 9, 215 => some ![(0 : ℤ), (-5 : ℤ), (-1 : ℤ), (-4 : ℤ)]
  | 9, 265 => some ![(2 : ℤ), (-8 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 9, 285 => some ![(5 : ℤ), (-5 : ℤ), (1 : ℤ), (-5 : ℤ)]
  | 9, 290 => some ![(0 : ℤ), (-1 : ℤ), (-4 : ℤ), (-4 : ℤ)]
  | 9, 315 => some ![(1 : ℤ), (-3 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 9, 365 => some ![(3 : ℤ), (-4 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 9, 385 => some ![(4 : ℤ), (-6 : ℤ), (3 : ℤ), (-6 : ℤ)]
  | 9, 390 => some ![(4 : ℤ), (-5 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 9, 415 => some ![(2 : ℤ), (-1 : ℤ), (4 : ℤ), (-7 : ℤ)]
  | 9, 465 => some ![(4 : ℤ), (-2 : ℤ), (0 : ℤ), (-7 : ℤ)]
  | 9, 485 => some ![(2 : ℤ), (-6 : ℤ), (4 : ℤ), (-7 : ℤ)]
  | 9, 490 => some ![(0 : ℤ), (-6 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 9, 515 => some ![(5 : ℤ), (-6 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 9, 565 => some ![(1 : ℤ), (-4 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 9, 585 => some ![(2 : ℤ), (-4 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 9, 590 => some ![(3 : ℤ), (-4 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 9, 615 => some ![(4 : ℤ), (-5 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 9, 665 => some ![(0 : ℤ), (0 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 9, 685 => some ![(1 : ℤ), (-3 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 9, 690 => some ![(4 : ℤ), (-2 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 9, 715 => some ![(0 : ℤ), (-5 : ℤ), (4 : ℤ), (-9 : ℤ)]
  | 9, 765 => some ![(1 : ℤ), (-7 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 9, 785 => some ![(6 : ℤ), (-6 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 9, 790 => some ![(5 : ℤ), (-6 : ℤ), (6 : ℤ), (-9 : ℤ)]
  | 9, 815 => some ![(6 : ℤ), (-5 : ℤ), (0 : ℤ), (-9 : ℤ)]
  | 9, 885 => some ![(5 : ℤ), (-9 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 9, 985 => some ![(2 : ℤ), (-12 : ℤ), (6 : ℤ), (-9 : ℤ)]
  | 9, 1085 => some ![(3 : ℤ), (-5 : ℤ), (7 : ℤ), (-11 : ℤ)]
  | 9, 1185 => some ![(1 : ℤ), (0 : ℤ), (4 : ℤ), (-12 : ℤ)]
  | 9, 1285 => some ![(4 : ℤ), (-6 : ℤ), (3 : ℤ), (-12 : ℤ)]
  | 9, 1385 => some ![(1 : ℤ), (-10 : ℤ), (4 : ℤ), (-12 : ℤ)]
  | 9, 1485 => some ![(1 : ℤ), (-7 : ℤ), (5 : ℤ), (-13 : ℤ)]
  | 9, 1585 => some ![(8 : ℤ), (-8 : ℤ), (4 : ℤ), (-13 : ℤ)]
  | 9, 1685 => some ![(2 : ℤ), (-6 : ℤ), (5 : ℤ), (-14 : ℤ)]
  | 9, 1785 => some ![(4 : ℤ), (-8 : ℤ), (3 : ℤ), (-14 : ℤ)]
  | 9, 1885 => some ![(7 : ℤ), (-10 : ℤ), (8 : ℤ), (-14 : ℤ)]
  | 9, 1985 => some ![(5 : ℤ), (-12 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 9, 2085 => some ![(11 : ℤ), (-10 : ℤ), (0 : ℤ), (-14 : ℤ)]
  | 9, 2185 => some ![(2 : ℤ), (-6 : ℤ), (5 : ℤ), (-16 : ℤ)]
  | 9, 2285 => some ![(0 : ℤ), (-8 : ℤ), (3 : ℤ), (-16 : ℤ)]
  | 9, 2385 => some ![(2 : ℤ), (-2 : ℤ), (6 : ℤ), (-17 : ℤ)]
  | 9, 2485 => some ![(1 : ℤ), (-7 : ℤ), (5 : ℤ), (-17 : ℤ)]
  | 9, 2585 => some ![(6 : ℤ), (-8 : ℤ), (10 : ℤ), (-17 : ℤ)]
  | 9, 2685 => some ![(2 : ℤ), (-2 : ℤ), (9 : ℤ), (-18 : ℤ)]
  | 9, 2785 => some ![(0 : ℤ), (-8 : ℤ), (7 : ℤ), (-18 : ℤ)]
  | 9, 2885 => some ![(2 : ℤ), (-10 : ℤ), (5 : ℤ), (-18 : ℤ)]
  | 9, 2985 => some ![(2 : ℤ), (-2 : ℤ), (6 : ℤ), (-19 : ℤ)]
  | 9, 3085 => some ![(5 : ℤ), (-7 : ℤ), (7 : ℤ), (-19 : ℤ)]
  | 9, 3185 => some ![(0 : ℤ), (-8 : ℤ), (12 : ℤ), (-19 : ℤ)]
  | 10, 10 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)]
  | 10, 15 => some ![(2 : ℤ), (0 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 10, 35 => some ![(4 : ℤ), (-2 : ℤ), (1 : ℤ), (-1 : ℤ)]
  | 10, 65 => some ![(2 : ℤ), (-2 : ℤ), (-1 : ℤ), (-2 : ℤ)]
  | 10, 85 => some ![(0 : ℤ), (-1 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 10, 90 => some ![(0 : ℤ), (0 : ℤ), (0 : ℤ), (-3 : ℤ)]
  | 10, 110 => some ![(3 : ℤ), (-3 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 10, 115 => some ![(0 : ℤ), (-4 : ℤ), (1 : ℤ), (-3 : ℤ)]
  | 10, 135 => some ![(2 : ℤ), (-4 : ℤ), (3 : ℤ), (-3 : ℤ)]
  | 10, 165 => some ![(3 : ℤ), (-2 : ℤ), (2 : ℤ), (-4 : ℤ)]
  | 10, 185 => some ![(2 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 190 => some ![(3 : ℤ), (-4 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 210 => some ![(0 : ℤ), (-5 : ℤ), (0 : ℤ), (-4 : ℤ)]
  | 10, 215 => some ![(4 : ℤ), (-5 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 265 => some ![(6 : ℤ), (-6 : ℤ), (3 : ℤ), (-4 : ℤ)]
  | 10, 290 => some ![(4 : ℤ), (-7 : ℤ), (4 : ℤ), (-4 : ℤ)]
  | 10, 310 => some ![(5 : ℤ), (-5 : ℤ), (1 : ℤ), (-5 : ℤ)]
  | 10, 315 => some ![(2 : ℤ), (-9 : ℤ), (1 : ℤ), (-4 : ℤ)]
  | 10, 365 => some ![(1 : ℤ), (-4 : ℤ), (2 : ℤ), (-6 : ℤ)]
  | 10, 390 => some ![(5 : ℤ), (-4 : ℤ), (3 : ℤ), (-6 : ℤ)]
  | 10, 410 => some ![(0 : ℤ), (-5 : ℤ), (0 : ℤ), (-6 : ℤ)]
  | 10, 415 => some ![(0 : ℤ), (-5 : ℤ), (5 : ℤ), (-6 : ℤ)]
  | 10, 465 => some ![(3 : ℤ), (-1 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 10, 490 => some ![(2 : ℤ), (-4 : ℤ), (2 : ℤ), (-7 : ℤ)]
  | 10, 510 => some ![(3 : ℤ), (-5 : ℤ), (3 : ℤ), (-7 : ℤ)]
  | 10, 515 => some ![(4 : ℤ), (-4 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 10, 565 => some ![(0 : ℤ), (-7 : ℤ), (1 : ℤ), (-7 : ℤ)]
  | 10, 590 => some ![(1 : ℤ), (0 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 10, 610 => some ![(0 : ℤ), (-3 : ℤ), (4 : ℤ), (-8 : ℤ)]
  | 10, 615 => some ![(1 : ℤ), (-3 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 10, 665 => some ![(2 : ℤ), (-6 : ℤ), (3 : ℤ), (-8 : ℤ)]
  | 10, 690 => some ![(0 : ℤ), (-7 : ℤ), (4 : ℤ), (-8 : ℤ)]
  | 10, 710 => some ![(4 : ℤ), (-7 : ℤ), (2 : ℤ), (-8 : ℤ)]
  | 10, 715 => some ![(2 : ℤ), (-7 : ℤ), (1 : ℤ), (-8 : ℤ)]
  | 10, 765 => some ![(0 : ℤ), (-3 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 10, 790 => some ![(0 : ℤ), (-4 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 10, 810 => some ![(2 : ℤ), (-4 : ℤ), (6 : ℤ), (-9 : ℤ)]
  | 10, 815 => some ![(2 : ℤ), (-4 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 10, 865 => some ![(3 : ℤ), (-7 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 10, 890 => some ![(2 : ℤ), (-8 : ℤ), (2 : ℤ), (-9 : ℤ)]
  | 10, 910 => some ![(1 : ℤ), (-9 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 10, 915 => some ![(8 : ℤ), (-6 : ℤ), (1 : ℤ), (-9 : ℤ)]
  | 10, 1010 => some ![(0 : ℤ), (-10 : ℤ), (0 : ℤ), (-9 : ℤ)]
  | 10, 1110 => some ![(5 : ℤ), (-13 : ℤ), (3 : ℤ), (-9 : ℤ)]
  | 10, 1210 => some ![(6 : ℤ), (-4 : ℤ), (2 : ℤ), (-11 : ℤ)]
  | 10, 1310 => some ![(5 : ℤ), (-9 : ℤ), (3 : ℤ), (-11 : ℤ)]
  | 10, 1410 => some ![(8 : ℤ), (-3 : ℤ), (4 : ℤ), (-12 : ℤ)]
  | 10, 1510 => some ![(4 : ℤ), (-9 : ℤ), (6 : ℤ), (-12 : ℤ)]
  | 10, 1610 => some ![(4 : ℤ), (-4 : ℤ), (4 : ℤ), (-13 : ℤ)]
  | 10, 1710 => some ![(9 : ℤ), (-5 : ℤ), (3 : ℤ), (-13 : ℤ)]
  | 10, 1810 => some ![(2 : ℤ), (-1 : ℤ), (6 : ℤ), (-14 : ℤ)]
  | 10, 1910 => some ![(1 : ℤ), (-6 : ℤ), (3 : ℤ), (-14 : ℤ)]
  | 10, 2010 => some ![(4 : ℤ), (-9 : ℤ), (8 : ℤ), (-14 : ℤ)]
  | 10, 2110 => some ![(3 : ℤ), (-12 : ℤ), (7 : ℤ), (-14 : ℤ)]
  | 10, 2210 => some ![(2 : ℤ), (-13 : ℤ), (2 : ℤ), (-14 : ℤ)]
  | 10, 2310 => some ![(3 : ℤ), (-14 : ℤ), (1 : ℤ), (-14 : ℤ)]
  | 10, 2410 => some ![(2 : ℤ), (-5 : ℤ), (6 : ℤ), (-16 : ℤ)]
  | 10, 2510 => some ![(5 : ℤ), (-8 : ℤ), (7 : ℤ), (-16 : ℤ)]
  | 10, 2610 => some ![(0 : ℤ), (-11 : ℤ), (8 : ℤ), (-16 : ℤ)]
  | 10, 2710 => some ![(1 : ℤ), (-5 : ℤ), (7 : ℤ), (-17 : ℤ)]
  | 10, 2810 => some ![(4 : ℤ), (-8 : ℤ), (8 : ℤ), (-17 : ℤ)]
  | 10, 2910 => some ![(3 : ℤ), (-11 : ℤ), (7 : ℤ), (-17 : ℤ)]
  | 10, 3010 => some ![(2 : ℤ), (-3 : ℤ), (6 : ℤ), (-18 : ℤ)]
  | 10, 3110 => some ![(1 : ℤ), (-8 : ℤ), (7 : ℤ), (-18 : ℤ)]
  | 10, 3210 => some ![(4 : ℤ), (-9 : ℤ), (4 : ℤ), (-18 : ℤ)]
  | 10, 3310 => some ![(5 : ℤ), (-12 : ℤ), (9 : ℤ), (-18 : ℤ)]
  | 10, 3410 => some ![(2 : ℤ), (-6 : ℤ), (6 : ℤ), (-19 : ℤ)]
  | 10, 3510 => some ![(5 : ℤ), (-9 : ℤ), (7 : ℤ), (-19 : ℤ)]
  | 10, 3610 => some ![(0 : ℤ), (-12 : ℤ), (8 : ℤ), (-19 : ℤ)]
  | _, _ => none

set_option maxHeartbeats 2000000 in
private theorem route_check_02_1 :
    routeValidCheck 0 2 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_1 : RouteValid 0 2 1 :=
  routeValid_of_check route_check_02_1

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_1 :
    smallSoundCheck 0 2 1 (small02 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_1 :
    SmallSound 0 2 1 (small02 1) :=
  smallSound_of_check sound_check_02_1

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_1 :
    smallCompleteCheck 0 2 1 (small02 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_1 :
    SmallComplete 0 2 1 (small02 1) :=
  smallComplete_of_check complete_check_02_1

set_option maxHeartbeats 2000000 in
theorem represents_02_1 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 1 n := by
  apply represents_all_of_route route_02_1
  · intro n s hle hrep
    exact represents_child02 (d := 5) (k := 1) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_1 sound_02_1 complete_02_1
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_2 :
    routeValidCheck 0 2 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_2 : RouteValid 0 2 2 :=
  routeValid_of_check route_check_02_2

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_2 :
    smallSoundCheck 0 2 2 (small02 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_2 :
    SmallSound 0 2 2 (small02 2) :=
  smallSound_of_check sound_check_02_2

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_2 :
    smallCompleteCheck 0 2 2 (small02 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_2 :
    SmallComplete 0 2 2 (small02 2) :=
  smallComplete_of_check complete_check_02_2

set_option maxHeartbeats 2000000 in
theorem represents_02_2 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 2 n := by
  apply represents_all_of_route route_02_2
  · intro n s hle hrep
    exact represents_child02 (d := 30) (k := 2) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_2 sound_02_2 complete_02_2
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_3 :
    routeValidCheck 0 2 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_3 : RouteValid 0 2 3 :=
  routeValid_of_check route_check_02_3

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_3 :
    smallSoundCheck 0 2 3 (small02 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_3 :
    SmallSound 0 2 3 (small02 3) :=
  smallSound_of_check sound_check_02_3

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_3 :
    smallCompleteCheck 0 2 3 (small02 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_3 :
    SmallComplete 0 2 3 (small02 3) :=
  smallComplete_of_check complete_check_02_3

set_option maxHeartbeats 2000000 in
theorem represents_02_3 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 3 n := by
  apply represents_all_of_route route_02_3
  · intro n s hle hrep
    exact represents_child02 (d := 55) (k := 3) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_3 sound_02_3 complete_02_3
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_4 :
    routeValidCheck 0 2 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_4 : RouteValid 0 2 4 :=
  routeValid_of_check route_check_02_4

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_4 :
    smallSoundCheck 0 2 4 (small02 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_4 :
    SmallSound 0 2 4 (small02 4) :=
  smallSound_of_check sound_check_02_4

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_4 :
    smallCompleteCheck 0 2 4 (small02 4) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_4 :
    SmallComplete 0 2 4 (small02 4) :=
  smallComplete_of_check complete_check_02_4

set_option maxHeartbeats 2000000 in
theorem represents_02_4 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 4 n := by
  apply represents_all_of_route route_02_4
  · intro n s hle hrep
    exact represents_child02 (d := 80) (k := 4) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_4 sound_02_4 complete_02_4
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_5 :
    routeValidCheck 0 2 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_5 : RouteValid 0 2 5 :=
  routeValid_of_check route_check_02_5

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_5 :
    smallSoundCheck 0 2 5 (small02 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_5 :
    SmallSound 0 2 5 (small02 5) :=
  smallSound_of_check sound_check_02_5

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_5 :
    smallCompleteCheck 0 2 5 (small02 5) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_5 :
    SmallComplete 0 2 5 (small02 5) :=
  smallComplete_of_check complete_check_02_5

set_option maxHeartbeats 2000000 in
theorem represents_02_5 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 5 n := by
  apply represents_all_of_route route_02_5
  · intro n s hle hrep
    exact represents_child02 (d := 105) (k := 5) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_5 sound_02_5 complete_02_5
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_6 :
    routeValidCheck 0 2 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_6 : RouteValid 0 2 6 :=
  routeValid_of_check route_check_02_6

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_6 :
    smallSoundCheck 0 2 6 (small02 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_6 :
    SmallSound 0 2 6 (small02 6) :=
  smallSound_of_check sound_check_02_6

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_6 :
    smallCompleteCheck 0 2 6 (small02 6) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_6 :
    SmallComplete 0 2 6 (small02 6) :=
  smallComplete_of_check complete_check_02_6

set_option maxHeartbeats 2000000 in
theorem represents_02_6 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 6 n := by
  apply represents_all_of_route route_02_6
  · intro n s hle hrep
    exact represents_child02 (d := 130) (k := 6) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_6 sound_02_6 complete_02_6
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_7 :
    routeValidCheck 0 2 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_7 : RouteValid 0 2 7 :=
  routeValid_of_check route_check_02_7

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_7 :
    smallSoundCheck 0 2 7 (small02 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_7 :
    SmallSound 0 2 7 (small02 7) :=
  smallSound_of_check sound_check_02_7

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_7 :
    smallCompleteCheck 0 2 7 (small02 7) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_7 :
    SmallComplete 0 2 7 (small02 7) :=
  smallComplete_of_check complete_check_02_7

set_option maxHeartbeats 2000000 in
theorem represents_02_7 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 7 n := by
  apply represents_all_of_route route_02_7
  · intro n s hle hrep
    exact represents_child02 (d := 155) (k := 7) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_7 sound_02_7 complete_02_7
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_8 :
    routeValidCheck 0 2 8 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_8 : RouteValid 0 2 8 :=
  routeValid_of_check route_check_02_8

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_8 :
    smallSoundCheck 0 2 8 (small02 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_8 :
    SmallSound 0 2 8 (small02 8) :=
  smallSound_of_check sound_check_02_8

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_8 :
    smallCompleteCheck 0 2 8 (small02 8) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_8 :
    SmallComplete 0 2 8 (small02 8) :=
  smallComplete_of_check complete_check_02_8

set_option maxHeartbeats 2000000 in
theorem represents_02_8 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 8 n := by
  apply represents_all_of_route route_02_8
  · intro n s hle hrep
    exact represents_child02 (d := 180) (k := 8) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_8 sound_02_8 complete_02_8
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_9 :
    routeValidCheck 0 2 9 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_9 : RouteValid 0 2 9 :=
  routeValid_of_check route_check_02_9

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_9 :
    smallSoundCheck 0 2 9 (small02 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_9 :
    SmallSound 0 2 9 (small02 9) :=
  smallSound_of_check sound_check_02_9

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_9 :
    smallCompleteCheck 0 2 9 (small02 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_9 :
    SmallComplete 0 2 9 (small02 9) :=
  smallComplete_of_check complete_check_02_9

set_option maxHeartbeats 2000000 in
theorem represents_02_9 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 9 n := by
  apply represents_all_of_route route_02_9
  · intro n s hle hrep
    exact represents_child02 (d := 205) (k := 9) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_9 sound_02_9 complete_02_9
      hn hn4 hn25 hlt

set_option maxHeartbeats 2000000 in
private theorem route_check_02_10 :
    routeValidCheck 0 2 10 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem route_02_10 : RouteValid 0 2 10 :=
  routeValid_of_check route_check_02_10

set_option maxHeartbeats 2000000 in
private theorem sound_check_02_10 :
    smallSoundCheck 0 2 10 (small02 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem sound_02_10 :
    SmallSound 0 2 10 (small02 10) :=
  smallSound_of_check sound_check_02_10

set_option maxHeartbeats 2000000 in
private theorem complete_check_02_10 :
    smallCompleteCheck 0 2 10 (small02 10) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem complete_02_10 :
    SmallComplete 0 2 10 (small02 10) :=
  smallComplete_of_check complete_check_02_10

set_option maxHeartbeats 2000000 in
theorem represents_02_10 :
    ∀ n : ℕ, 0 < n → ChildRep 0 2 10 n := by
  apply represents_all_of_route route_02_10
  · intro n s hle hrep
    exact represents_child02 (d := 230) (k := 10) (by norm_num) hle hrep
  · intro n hn hn4 hn25 hlt
    exact small_rep_of_table route_02_10 sound_02_10 complete_02_10
      hn hn4 hn25 hlt

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
