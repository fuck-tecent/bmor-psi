import Conjectures.Oeis.A111291ColtonProblem.PrimeSums

/- ===================== Mod2B_Tables.lean ===================== -/

/-
Module 2B: Multi-resolution prime tables up to 14,090,240 verified in PLift batches
via width-1 SWAR segmented sieve, Colton verification through 14,090,240,
zero-calculus lower bounds on `π(x)` for `[101, 10^7]` and `[2000, 10^7]`,
and `θ(10^7)` integral pinning.
-/

namespace ColtonTables

open Finset Real Chebyshev OeisA111291 ColtonSieve ColtonSWAR ColtonSmall ColtonFactor ColtonBase4096

def P1 : Array Nat := #[
  1028, 1035, 1044, 1049, 1057, 1060, 1068, 1075, 1084, 1093, 1100, 1108, 1113, 1121, 1127, 1134,
  1142, 1148, 1157, 1163, 1173, 1180, 1184, 1193, 1199, 1208, 1215, 1222, 1229, 1233, 1242, 1249,
  1254, 1264, 1271, 1276, 1283, 1289, 1295, 1303, 1310, 1315, 1322, 1329, 1336, 1342, 1349, 1356,
  1362, 1369, 1374, 1381, 1389, 1393, 1399, 1405, 1409, 1421, 1426, 1434, 1440, 1446, 1455, 1460,
  1469, 1475, 1482, 1489, 1498, 1505, 1514, 1519, 1526, 1532, 1540, 1547, 1555, 1560, 1569, 1574,
  1580, 1586, 1592, 1600, 1605, 1611, 1619, 1628, 1633, 1641, 1648, 1654, 1659, 1664, 1671, 1675,
  1681, 1686, 1696, 1700, 1709, 1716, 1722, 1733, 1739, 1746, 1753, 1757, 1764, 1771, 1777, 1786,
  1794, 1801, 1808, 1814, 1820, 1830, 1836, 1844, 1848, 1857, 1862, 1868, 1877, 1882, 1889, 1893,
  1900
]

def P2 : Array Nat := #[
  1900, 1912, 1924, 1938, 1948, 1962, 1975, 1986, 2002, 2016, 2029, 2042, 2053, 2068, 2082, 2097,
  2110, 2125, 2133, 2146, 2154, 2165, 2176, 2190, 2205, 2222, 2231, 2243, 2257, 2271, 2286, 2298,
  2312, 2323, 2334, 2346, 2360, 2373, 2388, 2397, 2413, 2429, 2441, 2455, 2466, 2482, 2493, 2507,
  2517, 2531, 2546, 2557, 2571, 2585, 2597, 2608, 2618, 2635, 2647, 2663, 2676, 2692, 2701, 2714,
  2725, 2735, 2745, 2757, 2769, 2781, 2795, 2810, 2818, 2832, 2845, 2858, 2870, 2883, 2896, 2909,
  2918, 2936, 2948, 2961, 2975, 2984, 2993, 3005, 3016, 3031, 3045, 3059, 3070, 3080, 3092, 3104,
  3124, 3136, 3149, 3159, 3172, 3185, 3199, 3208, 3221, 3230, 3242, 3251, 3267, 3279, 3288, 3301,
  3314, 3325, 3338, 3350, 3365, 3380, 3388, 3401, 3414, 3423, 3432, 3447, 3459, 3476, 3489, 3503,
  3512, 3525, 3540, 3553, 3562, 3577, 3590, 3607, 3619, 3631, 3642, 3652, 3666, 3678, 3692, 3705,
  3716, 3728, 3738, 3751, 3764, 3776, 3788, 3795, 3808, 3819, 3833, 3844, 3857, 3868, 3882, 3894,
  3908, 3922, 3934, 3945, 3958, 3969, 3985, 3995, 4006, 4018, 4025, 4038, 4052, 4059, 4072, 4087,
  4098, 4109, 4124, 4136, 4150, 4161, 4172, 4183, 4197, 4209, 4222, 4231, 4240, 4252, 4263, 4275,
  4288, 4300, 4314, 4326, 4337, 4349, 4363, 4375, 4391, 4403, 4417, 4428, 4446, 4455, 4471, 4483,
  4495, 4506, 4515, 4523, 4535, 4547, 4557, 4568, 4583, 4596, 4611, 4618, 4631, 4643, 4656, 4668,
  4678, 4690, 4700, 4714, 4723, 4735, 4746, 4756, 4767, 4780, 4791, 4802, 4815, 4827, 4840, 4849,
  4858, 4870, 4883, 4893, 4908, 4923, 4934, 4946, 4956, 4966, 4977, 4990, 5002, 5014, 5029, 5038,
  5051, 5065, 5075, 5089, 5100, 5113, 5124, 5137, 5152, 5162, 5175, 5186, 5196, 5204, 5216, 5229,
  5239, 5249, 5265, 5279, 5291, 5304, 5315, 5327, 5339, 5349, 5358, 5371, 5384, 5394, 5407, 5420,
  5432, 5442, 5453, 5466, 5477, 5489, 5503, 5512, 5520, 5532, 5548, 5562, 5573, 5582, 5593, 5605,
  5616, 5627, 5637, 5650, 5662, 5679, 5688, 5700, 5711, 5722, 5737, 5749, 5763, 5777, 5788, 5802,
  5814, 5825, 5835, 5848, 5862, 5872, 5885, 5900, 5908, 5922, 5932, 5943, 5949, 5963, 5979, 5993,
  6003, 6018, 6028, 6042, 6050, 6060, 6073, 6083, 6094, 6104, 6116, 6129, 6141, 6151, 6160, 6168,
  6179, 6194, 6208, 6217, 6226, 6240, 6253, 6263, 6270, 6283, 6294, 6304, 6316, 6328, 6336, 6348,
  6363, 6377, 6393, 6406, 6413, 6424, 6434, 6444, 6453, 6465, 6474, 6485, 6495, 6510, 6521, 6532,
  6542
]

def P3 : Array Nat := #[
  6542, 6595, 6636, 6682, 6734, 6780, 6820, 6864, 6906, 6951, 6999, 7047, 7095, 7145, 7190, 7234,
  7281, 7325, 7371, 7416, 7465, 7508, 7550, 7595, 7649, 7691, 7733, 7777, 7824, 7870, 7915, 7965,
  8009, 8057, 8103, 8148, 8187, 8235, 8277, 8321, 8363, 8413, 8453, 8499, 8548, 8580, 8630, 8677,
  8727, 8771, 8812, 8859, 8899, 8951, 9000, 9043, 9087, 9132, 9180, 9228, 9271, 9315, 9357, 9399,
  9439, 9485, 9533, 9580, 9618, 9663, 9708, 9756, 9805, 9847, 9886, 9924, 9971, 10021, 10062, 10105,
  10151, 10198, 10236, 10278, 10324, 10369, 10416, 10460, 10499, 10543, 10585, 10630, 10674, 10721, 10761, 10804,
  10846, 10888, 10930, 10981, 11021, 11066, 11110, 11156, 11196, 11240, 11282, 11328, 11371, 11419, 11462, 11510,
  11554, 11593, 11641, 11684, 11729, 11772, 11816, 11859, 11900, 11939, 11987, 12033, 12079, 12125, 12163, 12211,
  12251, 12291, 12333, 12376, 12425, 12466, 12507, 12549, 12589, 12641, 12680, 12732, 12777, 12819, 12861, 12907,
  12941, 12990, 13032, 13080, 13125, 13169, 13212, 13252, 13289, 13333, 13372, 13414, 13452, 13499, 13546, 13586,
  13631, 13672, 13712, 13756, 13807, 13850, 13894, 13937, 13982, 14030, 14072, 14117, 14159, 14200, 14242, 14282,
  14327, 14372, 14407, 14450, 14497, 14535, 14577, 14618, 14662, 14707, 14750, 14790, 14835, 14873, 14915, 14959,
  14999, 15045, 15086, 15121, 15167, 15204, 15247, 15294, 15334, 15368, 15408, 15450, 15495, 15541, 15585, 15624,
  15670, 15713, 15758, 15795, 15843, 15882, 15925, 15955, 16003, 16056, 16097, 16132, 16173, 16219, 16264, 16313,
  16357, 16399, 16433, 16472, 16519, 16563, 16601, 16647, 16690, 16731, 16775, 16822, 16869, 16910, 16954, 16993,
  17032, 17075, 17119, 17164, 17200, 17243, 17282, 17326, 17369, 17418, 17457, 17502, 17536, 17580, 17623, 17666,
  17704, 17745, 17789, 17833, 17877, 17917, 17957, 18001, 18038, 18079, 18118, 18166, 18205, 18243, 18285, 18322,
  18367, 18407, 18450, 18496, 18535, 18577, 18624, 18667, 18710, 18755, 18798, 18848, 18889, 18930, 18974, 19010,
  19045, 19089, 19130, 19173, 19213, 19254, 19290, 19328, 19370, 19415, 19453, 19493, 19541, 19580, 19628, 19666,
  19709, 19751, 19797, 19833, 19876, 19918, 19960, 20002, 20043, 20088, 20126, 20168, 20206, 20251, 20288, 20335,
  20379, 20428, 20476, 20513, 20552, 20595, 20632, 20672, 20709, 20745, 20787, 20835, 20870, 20908, 20946, 20986,
  21022, 21062, 21109, 21149, 21191, 21234, 21272, 21314, 21359, 21405, 21446, 21483, 21527, 21563, 21613, 21649,
  21695, 21735, 21776, 21815, 21859, 21906, 21950, 21990, 22031, 22069, 22106, 22151, 22196, 22236, 22276, 22310,
  22358, 22396, 22435, 22481, 22525, 22564, 22599, 22641, 22678, 22722, 22765, 22803, 22845, 22883, 22925, 22962,
  23000, 23042, 23079, 23125, 23168, 23202, 23247, 23287, 23332, 23371, 23413, 23469, 23509, 23543, 23589, 23631,
  23672, 23716, 23755, 23795, 23841, 23876, 23918, 23951, 23992, 24033, 24075, 24117, 24162, 24204, 24240, 24278,
  24318, 24363, 24397, 24438, 24477, 24525, 24564, 24615, 24651, 24694, 24729, 24768, 24812, 24858, 24897, 24933,
  24973, 25009, 25045, 25080, 25120, 25168, 25208, 25248, 25293, 25333, 25373, 25411, 25454, 25490, 25524, 25570,
  25607, 25647, 25684, 25723, 25768, 25805, 25844, 25884, 25919, 25961, 26000, 26039, 26086, 26125, 26167, 26202,
  26248, 26291, 26334, 26376, 26424, 26466, 26503, 26543, 26588, 26630, 26661, 26701, 26741, 26784, 26820, 26862,
  26899, 26938, 26979, 27019, 27063, 27103, 27150, 27188, 27223, 27267, 27307, 27352, 27393, 27434, 27480, 27521,
  27566, 27608, 27651, 27689, 27730, 27772, 27813, 27852, 27891, 27925, 27970, 28017, 28057, 28102, 28137, 28175,
  28223
]

def P4 : Array Nat := #[
  28223, 28546, 28865, 29181, 29504, 29828, 30152, 30480, 30789, 31107, 31431, 31725, 32055, 32366, 32683, 32995,
  33335, 33647, 33961, 34262, 34579, 34891, 35213, 35531, 35851, 36168, 36493, 36809, 37126, 37450, 37757, 38057,
  38368, 38666, 38980, 39311, 39627, 39949, 40264, 40558, 40883, 41202, 41519, 41817, 42132, 42445, 42745, 43073,
  43390, 43703, 44011, 44319, 44622, 44930, 45235, 45544, 45858, 46170, 46463, 46769, 47088, 47401, 47711, 48018,
  48340, 48640, 48954, 49258, 49569, 49878, 50185, 50505, 50805, 51101, 51392, 51709, 51999, 52297, 52609, 52915,
  53228, 53520, 53828, 54141, 54439, 54748, 55056, 55362, 55672, 55969, 56277, 56576, 56884, 57205, 57510, 57808,
  58096, 58417, 58720, 59019, 59323, 59627, 59906, 60209, 60509, 60807, 61124, 61432, 61737, 62044, 62336, 62648,
  62946, 63247, 63560, 63864, 64162, 64459, 64761, 65057, 65348, 65668, 65978, 66270, 66570, 66867, 67166, 67463,
  67763, 68052, 68356, 68662, 68970, 69274, 69571, 69872, 70169, 70474, 70767, 71065, 71357, 71654, 71971, 72262,
  72547, 72848, 73166, 73460, 73747, 74046, 74349, 74640, 74928, 75224, 75507, 75810, 76114, 76401, 76708, 76999,
  77279, 77584, 77869, 78155, 78460, 78769, 79063, 79368, 79667, 79968, 80265, 80563, 80844, 81150, 81432, 81737,
  82025, 82314, 82604, 82894, 83184, 83478, 83772, 84073, 84379, 84665, 84953, 85251, 85557, 85846, 86152, 86452,
  86756, 87054, 87337, 87616, 87917, 88221, 88507, 88795, 89082, 89378, 89667, 89975, 90288, 90580, 90871, 91155,
  91465, 91767, 92066, 92361, 92654, 92943, 93230, 93503, 93794, 94092, 94388, 94671, 94964, 95255, 95521, 95821,
  96113, 96416, 96693, 96996, 97291, 97588, 97887, 98187, 98460, 98751, 99045, 99349, 99627, 99915, 100205, 100493,
  100786, 101066, 101361, 101663, 101953, 102222, 102512, 102808, 103109, 103388, 103670, 103960, 104248, 104543, 104826, 105118,
  105407, 105715, 105991, 106286, 106565, 106870, 107179, 107454, 107738, 108040, 108293, 108580, 108870, 109162, 109464, 109764,
  110056, 110337, 110630, 110918, 111213, 111505, 111800, 112075, 112363, 112648, 112944, 113231, 113528, 113827, 114100, 114390,
  114700, 114992, 115273, 115562, 115842, 116124, 116400, 116684, 116973, 117251, 117542, 117826, 118120, 118415, 118688, 118973,
  119268, 119553, 119833, 120114, 120390, 120669, 120955, 121241, 121550, 121827, 122106, 122387, 122682, 122968, 123265, 123563,
  123841, 124107, 124403, 124690, 124972, 125261, 125545, 125825, 126129, 126411, 126711, 126986, 127265, 127546, 127829, 128130,
  128413, 128697, 128981, 129262, 129549, 129816, 130109, 130386, 130666, 130960, 131235, 131526, 131836, 132109, 132369, 132647,
  132937, 133210, 133500, 133800, 134085, 134354, 134650, 134930, 135227, 135510, 135805, 136082, 136361, 136639, 136942, 137232,
  137524, 137778, 138069, 138350, 138630, 138931, 139223, 139508, 139802, 140085, 140360, 140644, 140930, 141218, 141504, 141794,
  142071, 142341, 142626, 142919, 143210, 143489, 143764, 144066, 144348, 144622, 144917, 145200, 145481, 145760, 146045, 146330,
  146605, 146867, 147139, 147415, 147705, 147989, 148272, 148557, 148858, 149135, 149417, 149712, 150005, 150284, 150571, 150843,
  151128, 151423, 151693, 151982, 152252, 152526, 152798, 153099, 153384, 153659, 153947, 154214, 154499, 154765, 155064, 155341,
  155611
]

def P5 : Array Nat := #[
  155611, 156742, 157880, 159005, 160144, 161261, 162373, 163488, 164598, 165704, 166849, 167986, 169084, 170208, 171292, 172410,
  173514, 174621, 175761, 176861, 177974, 179082, 180197, 181311, 182420, 183536, 184634, 185766, 186866, 187974, 189111, 190210,
  191308, 192426, 193540, 194642, 195746, 196861, 198007, 199062, 200167, 201277, 202376, 203470, 204613, 205731, 206843, 207937,
  209014, 210106, 211205, 212305, 213390, 214492, 215594, 216703, 217807, 218882, 219973, 221051, 222165, 223284, 224358, 225464,
  226549, 227641, 228754, 229861, 230984, 232077, 233182, 234274, 235370, 236466, 237544, 238636, 239725, 240777, 241873, 242977,
  244069, 245167, 246282, 247365, 248429, 249467, 250562, 251628, 252687, 253764, 254867, 255943, 257024, 258142, 259244, 260285,
  261378, 262479, 263582, 264661, 265772, 266856, 267908, 268984, 270055, 271158, 272244, 273336, 274394, 275467, 276570, 277639,
  278737, 279821, 280882, 281955, 282992, 284073, 285162, 286283, 287346, 288429, 289511, 290594, 291640, 292690, 293777, 294847,
  295947, 297032, 298101, 299161, 300236, 301298, 302351, 303421, 304473, 305562, 306607, 307697, 308758, 309807, 310902, 312001,
  313085, 314161, 315260, 316324, 317368, 318408, 319493, 320569, 321634, 322699, 323777, 324836, 325892, 326952, 328041, 329116,
  330177, 331257, 332309, 333368, 334421, 335471, 336536, 337600, 338677, 339741, 340814, 341911, 342978, 344032, 345106, 346174,
  347259, 348326, 349373, 350444, 351487, 352552, 353610, 354678, 355720, 356781, 357854, 358907, 359952, 360995, 362075, 363140,
  364195, 365268, 366338, 367390, 368456, 369492, 370564, 371617, 372663, 373745, 374778, 375840, 376903, 377957, 379014, 380061,
  381113, 382158, 383218, 384250, 385311, 386360, 387408, 388460, 389513, 390544, 391581, 392626, 393710, 394772, 395817, 396868,
  397906, 398949, 399988, 401052, 402094, 403146, 404178, 405238, 406315, 407392, 408459, 409507, 410554, 411589, 412629, 413695,
  414771, 415781, 416825, 417873, 418899, 419976, 421016, 422062, 423119, 424172, 425185, 426258, 427276, 428335, 429386, 430437,
  431502, 432589, 433628, 434669, 435711, 436730, 437744, 438800, 439839, 440862, 441921, 442963, 443987, 445061, 446095, 447139,
  448182, 449226, 450297, 451338, 452412, 453415, 454451, 455486, 456517, 457564, 458636, 459679, 460717, 461774, 462805, 463830,
  464881, 465925, 466969, 468044, 469089, 470142, 471172, 472203, 473247, 474316, 475356, 476388, 477415, 478480, 479543, 480585,
  481615, 482659, 483715, 484731, 485755, 486794, 487820, 488857, 489887, 490926, 491960, 493002, 494051, 495089, 496118, 497156,
  498177, 499213, 500242, 501294, 502304, 503346, 504378, 505433, 506439, 507493, 508496, 509527, 510553, 511619, 512631, 513645,
  514705, 515749, 516787, 517818, 518854, 519884, 520939, 521964, 522988, 524007, 525034, 526068, 527072, 528136, 529148, 530217,
  531252, 532286, 533328, 534348, 535375, 536417, 537431, 538473, 539493, 540516, 541542, 542558, 543605, 544630, 545637, 546646,
  547712, 548711, 549752, 550772, 551814, 552858, 553883, 554925, 555941, 556957, 557991, 559035, 560059, 561070, 562129, 563125,
  564163, 565183, 566214, 567228, 568234, 569251, 570304, 571334, 572365, 573414, 574442, 575460, 576520, 577541, 578580, 579591,
  580619, 581656, 582667, 583706, 584751, 585791, 586799, 587845, 588867, 589896, 590909, 591933, 592937, 593958, 594980, 596002,
  597016, 598071, 599086, 600100, 601108, 602155, 603142, 604155, 605170, 606182, 607198, 608243, 609268, 610262, 611306, 612312,
  613334, 614374, 615393, 616438, 617464, 618492, 619511, 620525, 621559, 622560, 623600, 624624, 625656, 626659, 627670, 628688,
  629686, 630704, 631720, 632732, 633754, 634771, 635804, 636804, 637820, 638886, 639915, 640927, 641939, 642973, 643991, 645020,
  646005, 647025, 648052, 649084, 650082, 651087, 652114, 653129, 654170, 655160, 656180, 657175, 658197, 659197, 660196, 661227,
  662226, 663239, 664228, 665236, 666269, 667292, 668323, 669331, 670352, 671367, 672389, 673402, 674425, 675424, 676427, 677426,
  678426, 679461, 680470, 681498, 682513, 683511, 684518, 685553, 686547, 687583, 688588, 689632, 690646, 691663, 692668, 693707,
  694716, 695742, 696756, 697748, 698782, 699810, 700802, 701815, 702826, 703836, 704869, 705868, 706919, 707937, 708964, 709967,
  710976, 711975, 712974, 713971, 714998, 715981, 717019, 718038, 719035, 720039, 721070, 722087, 723104, 724117, 725124, 726127,
  727128, 728126, 729131, 730170, 731186, 732205, 733217, 734214, 735203, 736235, 737255, 738275, 739284, 740277, 741275, 742309,
  743287, 744299, 745299, 746316, 747323, 748329, 749316, 750331, 751333, 752342, 753327, 754335, 755375, 756375, 757391, 758371,
  759401, 760435, 761445, 762447, 763448, 764503, 765518, 766491, 767514, 768489, 769517, 770519, 771517, 772530, 773528, 774522,
  775549, 776559, 777578, 778539, 779563, 780581, 781575, 782592, 783618, 784612, 785647, 786640, 787643, 788622, 789635, 790634,
  791652, 792661, 793650, 794640, 795652, 796654, 797672, 798664, 799658, 800645, 801664, 802685, 803671, 804683, 805680, 806702,
  807738, 808716, 809705, 810773, 811762, 812763, 813783, 814786, 815780, 816777, 817804, 818756, 819768, 820783, 821758, 822738,
  823749, 824752, 825769, 826788, 827785, 828770, 829785, 830774, 831786, 832799, 833832, 834840, 835855, 836832, 837842, 838845,
  839845, 840867, 841864, 842861, 843828, 844809, 845800, 846798, 847799, 848777, 849802, 850804, 851788, 852777, 853752, 854735,
  855732, 856716, 857730, 858720, 859709, 860730, 861740, 862738, 863735, 864739, 865712, 866728, 867718, 868736, 869725, 870712,
  871735, 872717, 873728, 874707, 875703, 876692, 877667, 878665, 879662, 880642, 881639, 882625, 883619, 884622, 885626, 886658,
  887642, 888640, 889642, 890670, 891663, 892651, 893652, 894632, 895638, 896615, 897665, 898651, 899638, 900646, 901652, 902654,
  903648, 904679, 905678, 906669, 907634, 908609, 909582, 910568, 911572, 912579, 913538, 914551, 915556
]

/- ### Tier verification via width-1 SWAR segmented sieve -/

def checkSeg (arr : Array Nat) (base m perSeg segLen segIdx : Nat) : Bool :=
  let mask := primeMask (base + 1 + segLen * segIdx) segLen
  (List.range perSeg).all (fun r =>
    let j := perSeg * segIdx + r
    decide (arr[j + 1]! = arr[j]! + slicePop m mask (16 * m * r)))

def checkSegRange (arr : Array Nat) (base m perSeg segLen lo cnt : Nat) : Bool :=
  (List.range cnt).all (fun i => checkSeg arr base m perSeg segLen (lo + i))

private lemma checkSegRange_at {arr : Array Nat} {base m perSeg segLen lo cnt s : Nat}
    (h : checkSegRange arr base m perSeg segLen lo cnt = true) (h1 : lo ≤ s) (h2 : s < lo + cnt) :
    checkSeg arr base m perSeg segLen s = true := by
  unfold checkSegRange at h
  rw [List.all_eq_true] at h
  have hmem : s - lo ∈ List.range cnt := List.mem_range.mpr (by omega)
  have hres := h (s - lo) hmem
  rwa [show lo + (s - lo) = s by omega] at hres

private lemma checkSeg_at {arr : Array Nat} {base m perSeg segLen segIdx r : Nat}
    (h : checkSeg arr base m perSeg segLen segIdx = true) (hr : r < perSeg) :
    arr[perSeg * segIdx + r + 1]! =
      arr[perSeg * segIdx + r]! + slicePop m (primeMask (base + 1 + segLen * segIdx) segLen) (16 * m * r) := by
  unfold checkSeg at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have hres := h r (List.mem_range.mpr hr)
  exact decide_eq_true_eq.mp hres

private theorem tier_correct {arr : Array Nat} {base m perSeg segLen numSegs : Nat}
    (hm : 16 * m < 65535) (hper : 0 < perSeg) (hseg : perSeg * (16 * m) = segLen)
    (hlo : 1 ≤ base) (hhi : base + 1 + segLen * numSegs ≤ 14137600)
    (h0 : arr[0]! = Nat.primeCounting base)
    (hall : ∀ s < numSegs, checkSeg arr base m perSeg segLen s = true) :
    ∀ j ≤ perSeg * numSegs, arr[j]! = Nat.primeCounting (base + 16 * m * j) := by
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ j ih =>
    intro hj
    have hjlt : j < perSeg * numSegs := by omega
    let s := j / perSeg
    let r := j % perSeg
    have hs : s < numSegs := (Nat.div_lt_iff_lt_mul hper).mpr (by rw [Nat.mul_comm]; exact hjlt)
    have hr : r < perSeg := Nat.mod_lt j hper
    have hj_eq : perSeg * s + r = j := Nat.div_add_mod j perSeg
    have hstep := checkSeg_at (hall s hs) hr
    rw [hj_eq] at hstep
    rw [hstep, ih (by omega)]
    have hsub : 16 * m * r + 16 * m ≤ segLen := by
      have : 16 * m * (r + 1) ≤ 16 * m * perSeg := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm] at hseg
      rw [Nat.mul_succ] at this
      omega
    have hseg_hi : base + 1 + segLen * s + segLen ≤ 14137600 := by
      have : segLen * (s + 1) ≤ segLen * numSegs := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      omega
    have hcor := slicePop_correct (lo := base + 1 + segLen * s) (len := segLen)
      (m := m) (off := 16 * m * r) hm (by omega) hseg_hi hsub
    have hidx : base + 1 + segLen * s + 16 * m * r = base + 16 * m * j + 1 := by
      have hmul : segLen * s = 16 * m * (perSeg * s) := by
        rw [← hseg]; ring
      have hmul2 : 16 * m * j = 16 * m * (perSeg * s) + 16 * m * r := by
        rw [← hj_eq, Nat.mul_add]
      omega
    have hidx2 : base + 16 * m * j + 1 + 16 * m = base + 16 * m * (j + 1) + 1 := by
      rw [Nat.mul_succ]; omega
    rw [hidx, hidx2] at hcor
    simpa only [Nat.primeCounting] using hcor.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p1Check : PLift (checkSegRange P1 8192 4 128 8192 0 1 = true) := ⟨by decide +kernel⟩

theorem P1_correct : ∀ j ≤ 128, P1[j]! = Nat.primeCounting (8192 + 64 * j) := by
  have h0 : P1[0]! = Nat.primeCounting 8192 := by
    rw [← exactPiSmall_correct (by decide : 8192 ≤ 8192)]; decide +kernel
  exact tier_correct (m := 4) (perSeg := 128) (segLen := 8192) (numSegs := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0
    (fun s hs => checkSegRange_at p1Check.down (by omega) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p2Check : PLift (checkSegRange P2 16384 8 128 16384 0 3 = true) := ⟨by decide +kernel⟩

theorem P2_correct : ∀ j ≤ 384, P2[j]! = Nat.primeCounting (16384 + 128 * j) := by
  have h0 : P2[0]! = Nat.primeCounting 16384 := by
    have h1 := P1_correct 128 le_rfl
    have h2 : P2[0]! = P1[128]! := by decide +kernel
    simpa using h2.trans h1
  exact tier_correct (m := 8) (perSeg := 128) (segLen := 16384) (numSegs := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0
    (fun s hs => checkSegRange_at p2Check.down (by omega) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p3Check : PLift (checkSegRange P3 65536 32 32 16384 0 16 = true) := ⟨by decide +kernel⟩

theorem P3_correct : ∀ j ≤ 512, P3[j]! = Nat.primeCounting (65536 + 512 * j) := by
  have h0 : P3[0]! = Nat.primeCounting 65536 := by
    have h1 := P2_correct 384 le_rfl
    have h2 : P3[0]! = P2[384]! := by decide +kernel
    simpa using h2.trans h1
  exact tier_correct (m := 32) (perSeg := 32) (segLen := 16384) (numSegs := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0
    (fun s hs => checkSegRange_at p3Check.down (by omega) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch0 : PLift (checkSegRange P4 327680 256 4 16384 0 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch1 : PLift (checkSegRange P4 327680 256 4 16384 18 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch2 : PLift (checkSegRange P4 327680 256 4 16384 36 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch3 : PLift (checkSegRange P4 327680 256 4 16384 54 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch4 : PLift (checkSegRange P4 327680 256 4 16384 72 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch5 : PLift (checkSegRange P4 327680 256 4 16384 90 18 = true) := ⟨by decide +kernel⟩


theorem P4_correct : ∀ j ≤ 432, P4[j]! = Nat.primeCounting (327680 + 4096 * j) := by
  have h0 : P4[0]! = Nat.primeCounting 327680 := by
    have h1 := P3_correct 512 le_rfl
    have h2 : P4[0]! = P3[512]! := by decide +kernel
    simpa using h2.trans h1
  refine tier_correct (m := 256) (perSeg := 4) (segLen := 16384) (numSegs := 108)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0 (fun s hs => ?_)
  have hcases : (0 ≤ s ∧ s < 18) ∨ (18 ≤ s ∧ s < 36) ∨ (36 ≤ s ∧ s < 54) ∨ (54 ≤ s ∧ s < 72) ∨ (72 ≤ s ∧ s < 90) ∨ (90 ≤ s ∧ s < 108) := by omega
  rcases hcases with h | h | h | h | h | h
  · exact checkSegRange_at p4Batch0.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch1.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch2.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch3.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch4.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch5.down (by omega) (by omega)

def checkP5Batch (lo cnt : Nat) : Bool :=
  (List.range cnt).all (fun i =>
    let j := lo + i
    decide (P5[j + 1]! = P5[j]! + count16k (2097153 + 16384 * j)))

private lemma checkP5Batch_at {lo cnt j : Nat}
    (h : checkP5Batch lo cnt = true) (h1 : lo ≤ j) (h2 : j < lo + cnt) :
    P5[j + 1]! = P5[j]! + count16k (2097153 + 16384 * j) := by
  unfold checkP5Batch at h
  rw [List.all_eq_true] at h
  have hres := h (j - lo) (List.mem_range.mpr (by omega))
  dsimp only at hres
  rw [show lo + (j - lo) = j by omega] at hres
  exact decide_eq_true_eq.mp hres

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch0 : PLift (checkP5Batch 0 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch1 : PLift (checkP5Batch 25 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch2 : PLift (checkP5Batch 50 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch3 : PLift (checkP5Batch 75 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch4 : PLift (checkP5Batch 100 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch5 : PLift (checkP5Batch 125 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch6 : PLift (checkP5Batch 150 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch7 : PLift (checkP5Batch 175 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch8 : PLift (checkP5Batch 200 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch9 : PLift (checkP5Batch 225 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch10 : PLift (checkP5Batch 250 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch11 : PLift (checkP5Batch 275 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch12 : PLift (checkP5Batch 300 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch13 : PLift (checkP5Batch 325 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch14 : PLift (checkP5Batch 350 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch15 : PLift (checkP5Batch 375 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch16 : PLift (checkP5Batch 400 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch17 : PLift (checkP5Batch 425 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch18 : PLift (checkP5Batch 450 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch19 : PLift (checkP5Batch 475 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch20 : PLift (checkP5Batch 500 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch21 : PLift (checkP5Batch 525 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch22 : PLift (checkP5Batch 550 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch23 : PLift (checkP5Batch 575 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch24 : PLift (checkP5Batch 600 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch25 : PLift (checkP5Batch 625 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch26 : PLift (checkP5Batch 650 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch27 : PLift (checkP5Batch 675 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch28 : PLift (checkP5Batch 700 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch29 : PLift (checkP5Batch 725 7 = true) := ⟨by decide +kernel⟩


private lemma P5_step : ∀ j < 732, P5[j + 1]! = P5[j]! + count16k (2097153 + 16384 * j) := by
  intro j hj
  have hcases : (0 ≤ j ∧ j < 25) ∨ (25 ≤ j ∧ j < 50) ∨ (50 ≤ j ∧ j < 75) ∨ (75 ≤ j ∧ j < 100) ∨ (100 ≤ j ∧ j < 125) ∨ (125 ≤ j ∧ j < 150) ∨ (150 ≤ j ∧ j < 175) ∨ (175 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 225) ∨ (225 ≤ j ∧ j < 250) ∨ (250 ≤ j ∧ j < 275) ∨ (275 ≤ j ∧ j < 300) ∨ (300 ≤ j ∧ j < 325) ∨ (325 ≤ j ∧ j < 350) ∨ (350 ≤ j ∧ j < 375) ∨ (375 ≤ j ∧ j < 400) ∨ (400 ≤ j ∧ j < 425) ∨ (425 ≤ j ∧ j < 450) ∨ (450 ≤ j ∧ j < 475) ∨ (475 ≤ j ∧ j < 500) ∨ (500 ≤ j ∧ j < 525) ∨ (525 ≤ j ∧ j < 550) ∨ (550 ≤ j ∧ j < 575) ∨ (575 ≤ j ∧ j < 600) ∨ (600 ≤ j ∧ j < 625) ∨ (625 ≤ j ∧ j < 650) ∨ (650 ≤ j ∧ j < 675) ∨ (675 ≤ j ∧ j < 700) ∨ (700 ≤ j ∧ j < 725) ∨ (725 ≤ j ∧ j < 732) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checkP5Batch_at p5Batch0.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch1.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch2.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch3.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch4.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch5.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch6.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch7.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch8.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch9.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch10.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch11.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch12.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch13.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch14.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch15.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch16.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch17.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch18.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch19.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch20.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch21.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch22.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch23.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch24.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch25.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch26.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch27.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch28.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch29.down (by omega) (by omega)

theorem P5_correct : ∀ j ≤ 732, P5[j]! = Nat.primeCounting (2097152 + 16384 * j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := P4_correct 432 le_rfl
    have h2 : P5[0]! = P4[432]! := by decide +kernel
    simpa using h2.trans h1
  | succ j ih =>
    intro hj
    rw [P5_step j (by omega), ih (by omega)]
    have hcor := count16k_correct (lo := 2097153 + 16384 * j) (by omega) (by omega)
    rw [show 2097153 + 16384 * j + 16384 = 2097152 + 16384 * (j + 1) + 1 by omega] at hcor
    have hlo : (2097153 + 16384 * j).primeCounting' = (2097152 + 16384 * j).primeCounting := by
      rw [Nat.primeCounting, show 2097153 + 16384 * j = 2097152 + 16384 * j + 1 by omega]
    rw [hlo] at hcor
    exact hcor.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def pi10MCheck : PLift (P5[482]! + countBlock 360 9994241 = 664579) := ⟨by decide +kernel⟩

theorem pi_10M_eq : Nat.primeCounting 10000000 = 664579 := by
  have h1 := P5_correct 482 (by decide)
  have h2 := countBlock_correct (m := 360) (lo := 9994241) (by decide) (by decide) (by decide)
  have h3 := pi10MCheck.down
  have hidx1 : 2097152 + 16384 * 482 = 9994240 := by decide
  rw [hidx1] at h1
  have h4 : Nat.primeCounting' 10000001 = Nat.primeCounting' 9994241 + countBlock 360 9994241 := h2
  change Nat.primeCounting' 10000001 = 664579
  rw [h4]
  change P5[482]! = Nat.primeCounting' 9994241 at h1
  omega

/- ### Lookup functions `piLoTbl` and `piHiTbl` on `[0, 14090240]` -/

def piLoTbl (n : Nat) : Nat :=
  if n ≤ 8192 then exactPiSmall n
  else if n ≤ 16384 then P1[(n - 8192) / 64]!
  else if n ≤ 65536 then P2[(n - 16384) / 128]!
  else if n ≤ 327680 then P3[(n - 65536) / 512]!
  else if n ≤ 2097152 then P4[(n - 327680) / 4096]!
  else P5[(n - 2097152) / 16384]!

def piHiTbl (n : Nat) : Nat :=
  if n ≤ 8192 then exactPiSmall n
  else if n ≤ 16384 then P1[(n - 8192 + 63) / 64]!
  else if n ≤ 65536 then P2[(n - 16384 + 127) / 128]!
  else if n ≤ 327680 then P3[(n - 65536 + 511) / 512]!
  else if n ≤ 2097152 then P4[(n - 327680 + 4095) / 4096]!
  else P5[(n - 2097152 + 16383) / 16384]!

theorem piLoTbl_le {n : Nat} (hn : n ≤ 14090240) : piLoTbl n ≤ n.primeCounting := by
  unfold piLoTbl
  split_ifs with h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct h1]
  · rw [P1_correct ((n - 8192) / 64) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P2_correct ((n - 16384) / 128) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P3_correct ((n - 65536) / 512) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P4_correct ((n - 327680) / 4096) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P5_correct ((n - 2097152) / 16384) (by omega)]
    exact Nat.monotone_primeCounting (by omega)

theorem le_piHiTbl {n : Nat} (hn : n ≤ 14090240) : n.primeCounting ≤ piHiTbl n := by
  unfold piHiTbl
  split_ifs with h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct h1]
  · rw [P1_correct ((n - 8192 + 63) / 64) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P2_correct ((n - 16384 + 127) / 128) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P3_correct ((n - 65536 + 511) / 512) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P4_correct ((n - 327680 + 4095) / 4096) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P5_correct ((n - 2097152 + 16383) / 16384) (by omega)]
    exact Nat.monotone_primeCounting (by omega)


end ColtonTables
