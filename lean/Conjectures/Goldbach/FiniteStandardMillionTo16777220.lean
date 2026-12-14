import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace GoldbachMillionExtension

/-- A bit at each of the first `count` multiples of `period`. The
geometric-series quotient computes the whole mask in a single division. -/
private def periodic (d count : ℕ) : ℕ :=
  ((1 <<< (count*d))-1) / ((1 <<< d)-1)

private theorem periodic_succ {d : ℕ} (hd : 0 < d) (m : ℕ) :
    periodic d (m+1) = 2^d * periodic d m + 1 := by
  unfold periodic
  simp only [Nat.shiftLeft_eq, one_mul]
  have hb : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  have hdvd : (2^d-1) ∣ (2^(m*d)-1) :=
    Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨m, Nat.mul_comm m d⟩
  have hsplit : 2^((m+1)*d)-1 = (2^d-1) + (2^(m*d)-1)*2^d := by
    rw [Nat.succ_mul, Nat.pow_add, Nat.sub_mul, one_mul]
    have hle : 2^d ≤ 2^(m*d)*2^d := by
      simpa using Nat.mul_le_mul_right (2^d) (Nat.one_le_pow _ _ (by decide : 0 < 2))
    omega
  rw [hsplit, Nat.add_div_left _ (by omega), ← Nat.div_mul_right_comm hdvd]
  ac_rfl

private theorem periodic_hit {d : ℕ} (hd : 0 < d) (m k : ℕ) (hk : k < m) :
    (periodic d m).testBit (d*k) = true := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [periodic_succ hd, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega : d ≠ 0))]
    cases k with
    | zero => simp [hd]
    | succ k =>
      rw [Nat.mul_succ]
      simp only [show ¬ d*k+d < d by omega, ite_false, Nat.add_sub_cancel]
      exact ih k (by omega)

/-- Mark multiples of the odd divisor in the coordinates `2*(a+i)+1`. -/
private def mark (a width d : ℕ) : ℕ :=
  let phase := (a+(d+1)/2) % d
  periodic d ((width+d)/d+1) >>> phase

private theorem mark_hit {a width d i : ℕ} (hd : 0 < d) (ho : Odd d) (hi : i < width)
    (hDiv : d ∣ 2*(a+i)+1) : (mark a width d).testBit i = true := by
  let z := a+(d+1)/2
  let phase := z % d
  have hcop : d.Coprime 2 := Nat.coprime_two_right.mpr ho
  have hz : d ∣ z+i := by
    apply hcop.dvd_of_dvd_mul_left
    have hodd := Nat.odd_iff.mp ho
    rw [show 2*(z+i) = (2*(a+i)+1)+d by dsimp [z]; omega]
    exact (Nat.dvd_add_iff_left (dvd_rfl : d ∣ d)).mp hDiv
  have hzEq : z+i = (phase+i) + d*(z/d) := by
    have h := Nat.mod_add_div z d
    dsimp [phase]
    omega
  rw [hzEq, Nat.dvd_add_left (dvd_mul_right d (z/d))] at hz
  have hprod : d*((phase+i)/d) = phase+i := Nat.mul_div_cancel' hz
  have hle : (phase+i)/d ≤ (width+d)/d :=
    Nat.div_le_div_right (by have h := Nat.mod_lt z hd; dsimp [phase]; omega)
  unfold mark
  rw [Nat.testBit_shiftRight]
  change (periodic d ((width+d)/d+1)).testBit (phase+i) = true
  rw [← hprod]
  exact periodic_hit hd _ _ (by omega)

set_option maxRecDepth 12000 in
private def smallDivisors : List ℕ :=
  [
    3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49,
    51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97,
    99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145,
    147, 149, 151, 153, 155, 157, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193,
    195, 197, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 231, 233, 235, 237, 239, 241,
    243, 245, 247, 249, 251, 253, 255, 257, 259, 261, 263, 265, 267, 269, 271, 273, 275, 277, 279, 281, 283, 285, 287, 289,
    291, 293, 295, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 321, 323, 325, 327, 329, 331, 333, 335, 337,
    339, 341, 343, 345, 347, 349, 351, 353, 355, 357, 359, 361, 363, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 385,
    387, 389, 391, 393, 395, 397, 399, 401, 403, 405, 407, 409, 411, 413, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433,
    435, 437, 439, 441, 443, 445, 447, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481,
    483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511, 513, 515, 517, 519, 521, 523, 525, 527, 529,
    531, 533, 535, 537, 539, 541, 543, 545, 547, 549, 551, 553, 555, 557, 559, 561, 563, 565, 567, 569, 571, 573, 575, 577,
    579, 581, 583, 585, 587, 589, 591, 593, 595, 597, 599, 601, 603, 605, 607, 609, 611, 613, 615, 617, 619, 621, 623, 625,
    627, 629, 631, 633, 635, 637, 639, 641, 643, 645, 647, 649, 651, 653, 655, 657, 659, 661, 663, 665, 667, 669, 671, 673,
    675, 677, 679, 681, 683, 685, 687, 689, 691, 693, 695, 697, 699, 701, 703, 705, 707, 709, 711, 713, 715, 717, 719, 721,
    723, 725, 727, 729, 731, 733, 735, 737, 739, 741, 743, 745, 747, 749, 751, 753, 755, 757, 759, 761, 763, 765, 767, 769,
    771, 773, 775, 777, 779, 781, 783, 785, 787, 789, 791, 793, 795, 797, 799, 801, 803, 805, 807, 809, 811, 813, 815, 817,
    819, 821, 823, 825, 827, 829, 831, 833, 835, 837, 839, 841, 843, 845, 847, 849, 851, 853, 855, 857, 859, 861, 863, 865,
    867, 869, 871, 873, 875, 877, 879, 881, 883, 885, 887, 889, 891, 893, 895, 897, 899, 901, 903, 905, 907, 909, 911, 913,
    915, 917, 919, 921, 923, 925, 927, 929, 931, 933, 935, 937, 939, 941, 943, 945, 947, 949, 951, 953, 955, 957, 959, 961,
    963, 965, 967, 969, 971, 973, 975, 977, 979, 981, 983, 985, 987, 989, 991, 993, 995, 997, 999, 1001, 1003, 1005, 1007, 1009,
    1011, 1013, 1015, 1017, 1019, 1021, 1023, 1025, 1027, 1029, 1031, 1033, 1035, 1037, 1039, 1041, 1043, 1045, 1047, 1049, 1051, 1053, 1055, 1057,
    1059, 1061, 1063, 1065, 1067, 1069, 1071, 1073, 1075, 1077, 1079, 1081, 1083, 1085, 1087, 1089, 1091, 1093, 1095, 1097, 1099, 1101, 1103, 1105,
    1107, 1109, 1111, 1113, 1115, 1117, 1119, 1121, 1123, 1125, 1127, 1129, 1131, 1133, 1135, 1137, 1139, 1141, 1143, 1145, 1147, 1149, 1151, 1153,
    1155, 1157, 1159, 1161, 1163, 1165, 1167, 1169, 1171, 1173, 1175, 1177, 1179, 1181, 1183, 1185, 1187, 1189, 1191, 1193, 1195, 1197, 1199, 1201,
    1203, 1205, 1207, 1209, 1211, 1213, 1215, 1217, 1219, 1221, 1223, 1225, 1227, 1229, 1231, 1233, 1235, 1237, 1239, 1241, 1243, 1245, 1247, 1249,
    1251, 1253, 1255, 1257, 1259, 1261, 1263, 1265, 1267, 1269, 1271, 1273, 1275, 1277, 1279, 1281, 1283, 1285, 1287, 1289, 1291, 1293, 1295, 1297,
    1299, 1301, 1303, 1305, 1307, 1309, 1311, 1313, 1315, 1317, 1319, 1321, 1323, 1325, 1327, 1329, 1331, 1333, 1335, 1337, 1339, 1341, 1343, 1345,
    1347, 1349, 1351, 1353, 1355, 1357, 1359, 1361, 1363, 1365, 1367, 1369, 1371, 1373, 1375, 1377, 1379, 1381, 1383, 1385, 1387, 1389, 1391, 1393,
    1395, 1397, 1399, 1401, 1403, 1405, 1407, 1409, 1411, 1413, 1415, 1417, 1419, 1421, 1423, 1425, 1427, 1429, 1431, 1433, 1435, 1437, 1439, 1441,
    1443, 1445, 1447, 1449, 1451, 1453, 1455, 1457, 1459, 1461, 1463, 1465, 1467, 1469, 1471, 1473, 1475, 1477, 1479, 1481, 1483, 1485, 1487, 1489,
    1491, 1493, 1495, 1497, 1499, 1501, 1503, 1505, 1507, 1509, 1511, 1513, 1515, 1517, 1519, 1521, 1523, 1525, 1527, 1529, 1531, 1533, 1535, 1537,
    1539, 1541, 1543, 1545, 1547, 1549, 1551, 1553, 1555, 1557, 1559, 1561, 1563, 1565, 1567, 1569, 1571, 1573, 1575, 1577, 1579, 1581, 1583, 1585,
    1587, 1589, 1591, 1593, 1595, 1597, 1599, 1601, 1603, 1605, 1607, 1609, 1611, 1613, 1615, 1617, 1619, 1621, 1623, 1625, 1627, 1629, 1631, 1633,
    1635, 1637, 1639, 1641, 1643, 1645, 1647, 1649, 1651, 1653, 1655, 1657, 1659, 1661, 1663, 1665, 1667, 1669, 1671, 1673, 1675, 1677, 1679, 1681,
    1683, 1685, 1687, 1689, 1691, 1693, 1695, 1697, 1699, 1701, 1703, 1705, 1707, 1709, 1711, 1713, 1715, 1717, 1719, 1721, 1723, 1725, 1727, 1729,
    1731, 1733, 1735, 1737, 1739, 1741, 1743, 1745, 1747, 1749, 1751, 1753, 1755, 1757, 1759, 1761, 1763, 1765, 1767, 1769, 1771, 1773, 1775, 1777,
    1779, 1781, 1783, 1785, 1787, 1789, 1791, 1793, 1795, 1797, 1799, 1801, 1803, 1805, 1807, 1809, 1811, 1813, 1815, 1817, 1819, 1821, 1823, 1825,
    1827, 1829, 1831, 1833, 1835, 1837, 1839, 1841, 1843, 1845, 1847, 1849, 1851, 1853, 1855, 1857, 1859, 1861, 1863, 1865, 1867, 1869, 1871, 1873,
    1875, 1877, 1879, 1881, 1883, 1885, 1887, 1889, 1891, 1893, 1895, 1897, 1899, 1901, 1903, 1905, 1907, 1909, 1911, 1913, 1915, 1917, 1919, 1921,
    1923, 1925, 1927, 1929, 1931, 1933, 1935, 1937, 1939, 1941, 1943, 1945, 1947, 1949, 1951, 1953, 1955, 1957, 1959, 1961, 1963, 1965, 1967, 1969,
    1971, 1973, 1975, 1977, 1979, 1981, 1983, 1985, 1987, 1989, 1991, 1993, 1995, 1997, 1999, 2001, 2003, 2005, 2007, 2009, 2011, 2013, 2015, 2017,
    2019, 2021, 2023, 2025, 2027, 2029, 2031, 2033, 2035, 2037, 2039, 2041, 2043, 2045, 2047, 2049, 2051, 2053, 2055, 2057, 2059, 2061, 2063, 2065,
    2067, 2069, 2071, 2073, 2075, 2077, 2079, 2081, 2083, 2085, 2087, 2089, 2091, 2093, 2095, 2097, 2099, 2101, 2103, 2105, 2107, 2109, 2111, 2113,
    2115, 2117, 2119, 2121, 2123, 2125, 2127, 2129, 2131, 2133, 2135, 2137, 2139, 2141, 2143, 2145, 2147, 2149, 2151, 2153, 2155, 2157, 2159, 2161,
    2163, 2165, 2167, 2169, 2171, 2173, 2175, 2177, 2179, 2181, 2183, 2185, 2187, 2189, 2191, 2193, 2195, 2197, 2199, 2201, 2203, 2205, 2207, 2209,
    2211, 2213, 2215, 2217, 2219, 2221, 2223, 2225, 2227, 2229, 2231, 2233, 2235, 2237, 2239, 2241, 2243, 2245, 2247, 2249, 2251, 2253, 2255, 2257,
    2259, 2261, 2263, 2265, 2267, 2269, 2271, 2273, 2275, 2277, 2279, 2281, 2283, 2285, 2287, 2289, 2291, 2293, 2295, 2297, 2299, 2301, 2303, 2305,
    2307, 2309, 2311, 2313, 2315, 2317, 2319, 2321, 2323, 2325, 2327, 2329, 2331, 2333, 2335, 2337, 2339, 2341, 2343, 2345, 2347, 2349, 2351, 2353,
    2355, 2357, 2359, 2361, 2363, 2365, 2367, 2369, 2371, 2373, 2375, 2377, 2379, 2381, 2383, 2385, 2387, 2389, 2391, 2393, 2395, 2397, 2399, 2401,
    2403, 2405, 2407, 2409, 2411, 2413, 2415, 2417, 2419, 2421, 2423, 2425, 2427, 2429, 2431, 2433, 2435, 2437, 2439, 2441, 2443, 2445, 2447, 2449,
    2451, 2453, 2455, 2457, 2459, 2461, 2463, 2465, 2467, 2469, 2471, 2473, 2475, 2477, 2479, 2481, 2483, 2485, 2487, 2489, 2491, 2493, 2495, 2497,
    2499, 2501, 2503, 2505, 2507, 2509, 2511, 2513, 2515, 2517, 2519, 2521, 2523, 2525, 2527, 2529, 2531, 2533, 2535, 2537, 2539, 2541, 2543, 2545,
    2547, 2549, 2551, 2553, 2555, 2557, 2559, 2561, 2563, 2565, 2567, 2569, 2571, 2573, 2575, 2577, 2579, 2581, 2583, 2585, 2587, 2589, 2591, 2593,
    2595, 2597, 2599, 2601, 2603, 2605, 2607, 2609, 2611, 2613, 2615, 2617, 2619, 2621, 2623, 2625, 2627, 2629, 2631, 2633, 2635, 2637, 2639, 2641,
    2643, 2645, 2647, 2649, 2651, 2653, 2655, 2657, 2659, 2661, 2663, 2665, 2667, 2669, 2671, 2673, 2675, 2677, 2679, 2681, 2683, 2685, 2687, 2689,
    2691, 2693, 2695, 2697, 2699, 2701, 2703, 2705, 2707, 2709, 2711, 2713, 2715, 2717, 2719, 2721, 2723, 2725, 2727, 2729, 2731, 2733, 2735, 2737,
    2739, 2741, 2743, 2745, 2747, 2749, 2751, 2753, 2755, 2757, 2759, 2761, 2763, 2765, 2767, 2769, 2771, 2773, 2775, 2777, 2779, 2781, 2783, 2785,
    2787, 2789, 2791, 2793, 2795, 2797, 2799, 2801, 2803, 2805, 2807, 2809, 2811, 2813, 2815, 2817, 2819, 2821, 2823, 2825, 2827, 2829, 2831, 2833,
    2835, 2837, 2839, 2841, 2843, 2845, 2847, 2849, 2851, 2853, 2855, 2857, 2859, 2861, 2863, 2865, 2867, 2869, 2871, 2873, 2875, 2877, 2879, 2881,
    2883, 2885, 2887, 2889, 2891, 2893, 2895, 2897, 2899, 2901, 2903, 2905, 2907, 2909, 2911, 2913, 2915, 2917, 2919, 2921, 2923, 2925, 2927, 2929,
    2931, 2933, 2935, 2937, 2939, 2941, 2943, 2945, 2947, 2949, 2951, 2953, 2955, 2957, 2959, 2961, 2963, 2965, 2967, 2969, 2971, 2973, 2975, 2977,
    2979, 2981, 2983, 2985, 2987, 2989, 2991, 2993, 2995, 2997, 2999, 3001, 3003, 3005, 3007, 3009, 3011, 3013, 3015, 3017, 3019, 3021, 3023, 3025,
    3027, 3029, 3031, 3033, 3035, 3037, 3039, 3041, 3043, 3045, 3047, 3049, 3051, 3053, 3055, 3057, 3059, 3061, 3063, 3065, 3067, 3069, 3071, 3073,
    3075, 3077, 3079, 3081, 3083, 3085, 3087, 3089, 3091, 3093, 3095, 3097, 3099, 3101, 3103, 3105, 3107, 3109, 3111, 3113, 3115, 3117, 3119, 3121,
    3123, 3125, 3127, 3129, 3131, 3133, 3135, 3137, 3139, 3141, 3143, 3145, 3147, 3149, 3151, 3153, 3155, 3157, 3159, 3161, 3163, 3165, 3167, 3169,
    3171, 3173, 3175, 3177, 3179, 3181, 3183, 3185, 3187, 3189, 3191, 3193, 3195, 3197, 3199, 3201, 3203, 3205, 3207, 3209, 3211, 3213, 3215, 3217,
    3219, 3221, 3223, 3225, 3227, 3229, 3231, 3233, 3235, 3237, 3239, 3241, 3243, 3245, 3247, 3249, 3251, 3253, 3255, 3257, 3259, 3261, 3263, 3265,
    3267, 3269, 3271, 3273, 3275, 3277, 3279, 3281, 3283, 3285, 3287, 3289, 3291, 3293, 3295, 3297, 3299, 3301, 3303, 3305, 3307, 3309, 3311, 3313,
    3315, 3317, 3319, 3321, 3323, 3325, 3327, 3329, 3331, 3333, 3335, 3337, 3339, 3341, 3343, 3345, 3347, 3349, 3351, 3353, 3355, 3357, 3359, 3361,
    3363, 3365, 3367, 3369, 3371, 3373, 3375, 3377, 3379, 3381, 3383, 3385, 3387, 3389, 3391, 3393, 3395, 3397, 3399, 3401, 3403, 3405, 3407, 3409,
    3411, 3413, 3415, 3417, 3419, 3421, 3423, 3425, 3427, 3429, 3431, 3433, 3435, 3437, 3439, 3441, 3443, 3445, 3447, 3449, 3451, 3453, 3455, 3457,
    3459, 3461, 3463, 3465, 3467, 3469, 3471, 3473, 3475, 3477, 3479, 3481, 3483, 3485, 3487, 3489, 3491, 3493, 3495, 3497, 3499, 3501, 3503, 3505,
    3507, 3509, 3511, 3513, 3515, 3517, 3519, 3521, 3523, 3525, 3527, 3529, 3531, 3533, 3535, 3537, 3539, 3541, 3543, 3545, 3547, 3549, 3551, 3553,
    3555, 3557, 3559, 3561, 3563, 3565, 3567, 3569, 3571, 3573, 3575, 3577, 3579, 3581, 3583, 3585, 3587, 3589, 3591, 3593, 3595, 3597, 3599, 3601,
    3603, 3605, 3607, 3609, 3611, 3613, 3615, 3617, 3619, 3621, 3623, 3625, 3627, 3629, 3631, 3633, 3635, 3637, 3639, 3641, 3643, 3645, 3647, 3649,
    3651, 3653, 3655, 3657, 3659, 3661, 3663, 3665, 3667, 3669, 3671, 3673, 3675, 3677, 3679, 3681, 3683, 3685, 3687, 3689, 3691, 3693, 3695, 3697,
    3699, 3701, 3703, 3705, 3707, 3709, 3711, 3713, 3715, 3717, 3719, 3721, 3723, 3725, 3727, 3729, 3731, 3733, 3735, 3737, 3739, 3741, 3743, 3745,
    3747, 3749, 3751, 3753, 3755, 3757, 3759, 3761, 3763, 3765, 3767, 3769, 3771, 3773, 3775, 3777, 3779, 3781, 3783, 3785, 3787, 3789, 3791, 3793,
    3795, 3797, 3799, 3801, 3803, 3805, 3807, 3809, 3811, 3813, 3815, 3817, 3819, 3821, 3823, 3825, 3827, 3829, 3831, 3833, 3835, 3837, 3839, 3841,
    3843, 3845, 3847, 3849, 3851, 3853, 3855, 3857, 3859, 3861, 3863, 3865, 3867, 3869, 3871, 3873, 3875, 3877, 3879, 3881, 3883, 3885, 3887, 3889,
    3891, 3893, 3895, 3897, 3899, 3901, 3903, 3905, 3907, 3909, 3911, 3913, 3915, 3917, 3919, 3921, 3923, 3925, 3927, 3929, 3931, 3933, 3935, 3937,
    3939, 3941, 3943, 3945, 3947, 3949, 3951, 3953, 3955, 3957, 3959, 3961, 3963, 3965, 3967, 3969, 3971, 3973, 3975, 3977, 3979, 3981, 3983, 3985,
    3987, 3989, 3991, 3993, 3995, 3997, 3999, 4001, 4003, 4005, 4007, 4009, 4011, 4013, 4015, 4017, 4019, 4021, 4023, 4025, 4027, 4029, 4031, 4033,
    4035, 4037, 4039, 4041, 4043, 4045, 4047, 4049, 4051, 4053, 4055, 4057, 4059, 4061, 4063, 4065, 4067, 4069, 4071, 4073, 4075, 4077, 4079, 4081,
    4083, 4085, 4087, 4089, 4091, 4093, 4095]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem divisorTable : (List.range 2047).map (fun k => 2*k+3) = smallDivisors := by
  decide +kernel

private def anchors : List ℕ :=
  [
    1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48,
    50, 51, 53, 54, 56, 63, 65, 68, 69, 74, 75, 78, 81, 83, 86, 89, 90, 95, 96, 98, 99, 105, 111, 113,
    114, 116, 119, 120, 125, 128, 131, 134, 135, 138, 140, 141, 146, 153, 155, 156, 158, 165, 168, 173, 174, 176, 179, 183,
    186, 189, 191, 194, 198, 200, 204, 209, 210, 215, 216, 219, 221, 224, 228, 230, 231, 233, 239, 243, 245, 249, 251, 254,
    260, 261, 270, 273, 278, 281, 284, 285, 288, 293, 296, 299, 300, 303, 306, 308, 309, 315, 320, 321, 323, 326, 329, 330,
    336, 338, 341, 345, 350, 354, 359, 363, 366, 369, 371, 375, 378, 380, 384, 386, 393, 398, 404, 405, 410, 411, 413, 414,
    419, 426, 428, 429, 431, 438, 440, 441, 443, 453, 455, 459, 464, 468, 470, 473, 476, 483, 485, 488, 491, 495, 498, 504,
    506, 509, 510]

set_option maxRecDepth 12000 in
private theorem anchorsChecked : anchors.all (fun r => decide (r < 512 ∧ (2*r+1).Prime)) = true := by
  decide +kernel

private theorem foldOr_hit (f : ℕ → ℕ) (L : List ℕ) (i d : ℕ) (h : d ∈ L)
    (hd : (f d).testBit i = true) : ((L.foldr (fun x acc => f x ||| acc) 0)).testBit i = true := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Or.inl hd
    · exact Or.inr (ih mem)

private theorem foldAnd_hit (f : ℕ → ℕ) (L : List ℕ) (i mask : ℕ)
    (hMask : mask.testBit i = true) (h : ∀ x ∈ L, (f x).testBit i = true) :
    ((L.foldr (fun x acc => f x &&& acc) mask)).testBit i = true := by
  induction L with
  | nil => exact hMask
  | cons x L ih =>
    rw [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private def width : ℕ := 262144
private def base (block : ℕ) : ℕ := 499489 + block*width

private def uncovered (block : ℕ) : ℕ :=
  let composite := smallDivisors.foldr (fun d acc => mark (base block) (width+511) d ||| acc) 0
  anchors.foldr (fun r acc => (composite >>> (511-r)) &&& acc) ((1 <<< width)-1)

private theorem composite_hit {block i : ℕ}
    (hi : i < width+511) (hStart : 2 ≤ 2*(base block+i)+1)
    (hEnd : 2*(base block+i)+1 ≤ 16777217)
    (hComposite : ¬ (2*(base block+i)+1).Prime) :
    (smallDivisors.foldr (fun d acc => mark (base block) (width+511) d ||| acc) 0).testBit i = true := by
  let q := 2*(base block+i)+1
  let d := q.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdq : d ∣ q := Nat.minFac_dvd q
  have hdOdd : Odd d := hd.odd_of_ne_two (fun h => by
    have h2 : 2 ∣ q := h ▸ hdq
    dsimp [q] at h2
    omega)
  have hdLe : d < 4096 := by
    have hdSq : d^2 ≤ q := Nat.minFac_sq_le_self (by omega) hComposite
    by_contra! h
    have : d = 4096 := by
      by_contra hne
      have ht : 4097 ≤ d := by omega
      have hBig' : 4097^2 ≤ d^2 := Nat.pow_le_pow_left ht _
      omega
    rw [this, Nat.odd_iff] at hdOdd
    omega
  have hdMem : d ∈ smallDivisors := by
    have hd3 := (hd.odd_iff).mp hdOdd
    have hdMod := Nat.odd_iff.mp hdOdd
    rw [← divisorTable]
    apply List.mem_map.mpr
    exact ⟨(d-3)/2, List.mem_range.mpr (by omega), by omega⟩
  exact foldOr_hit _ smallDivisors i d hdMem (mark_hit hd.pos hdOdd hi hdq)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block00 : uncovered 0 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block01 : uncovered 1 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block02 : uncovered 2 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block03 : uncovered 3 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block04 : uncovered 4 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block05 : uncovered 5 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block06 : uncovered 6 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block07 : uncovered 7 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block08 : uncovered 8 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block09 : uncovered 9 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block10 : uncovered 10 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block11 : uncovered 11 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block12 : uncovered 12 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block13 : uncovered 13 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block14 : uncovered 14 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block15 : uncovered 15 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block16 : uncovered 16 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block17 : uncovered 17 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block18 : uncovered 18 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block19 : uncovered 19 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block20 : uncovered 20 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block21 : uncovered 21 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block22 : uncovered 22 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block23 : uncovered 23 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block24 : uncovered 24 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block25 : uncovered 25 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block26 : uncovered 26 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block27 : uncovered 27 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block28 : uncovered 28 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block29 : uncovered 29 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem block30 : uncovered 30 = 0 := by
  decide +kernel

private theorem coverBlock (b : ℕ) (hb : b < 31) : uncovered b = 0 := by
  interval_cases b
  · exact block00
  · exact block01
  · exact block02
  · exact block03
  · exact block04
  · exact block05
  · exact block06
  · exact block07
  · exact block08
  · exact block09
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30

theorem covered {n : ℕ} (hlo : 1000002 ≤ n) (hhi : n ≤ 16777220) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  obtain ⟨m, hm⟩ := he
  let block := (m-500001)/width
  let i := (m-500001) % width
  have hdiv := Nat.div_add_mod (m-500001) width
  have hi : i < width := Nat.mod_lt _ (by decide)
  have hb : block < 31 := by dsimp [block,width] at *; omega
  have hzero : uncovered block = 0 := coverBlock block hb
  by_contra! hNo
  have hAll : ∀ r ∈ anchors,
      ((smallDivisors.foldr (fun d acc => mark (base block) (width+511) d ||| acc) 0) >>> (511-r)).testBit i = true := by
    intro r hr
    obtain ⟨hrLt,hp⟩ := of_decide_eq_true (List.all_eq_true.mp anchorsChecked r hr)
    have hsum : (2*r+1)+(2*(base block+(511-r+i))+1) = n := by
      dsimp [base,block,i,width] at *
      omega
    have hp3 : 3 ≤ 2*r+1 := by
      have := hp.two_le
      omega
    rw [Nat.testBit_shiftRight]
    exact composite_hit (by omega) (by omega) (by omega) (hNo _ _ hp · hsum)
  have hMask : ((1 <<< width)-1 : ℕ).testBit i = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  have hOne : (uncovered block).testBit i = true := by
    unfold uncovered
    dsimp only
    apply foldAnd_hit
    · exact hMask
    · exact hAll
  simp [hzero] at hOne

end GoldbachMillionExtension

theorem Conjectures.Goldbach.FiniteStandardMillionTo16777220 :
    ∀ n : ℕ, 1000002 ≤ n → n ≤ 16777220 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n :=
  fun _ => GoldbachMillionExtension.covered
