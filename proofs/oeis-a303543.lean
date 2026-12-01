import OMAStatements.S_oeis_a303543

/-!
# A303543: sums of two squares and two Catalan numbers

Source: https://oeis.org/A303543

A303543 (offset 1): `a(n)` is the number of ways to write `n` as `a^2 + b^2 + C(k) + C(m)` with
`0 ≤ a ≤ b` and `0 < k ≤ m`, where `C(k)` denotes the Catalan number `binomial(2k,k)/(k+1)`:
0, 1, 2, 3, 2, 3, 4, 4, 2, 3, …  For example `2 = 0^2 + 0^2 + C(1) + C(1)`.

Conjecture (Zhi-Wei Sun, Apr 25 2018): `a(n) > 0` for all `n > 1`. In other words, any integer
`n > 1` can be written as the sum of two squares and two Catalan numbers. The entry notes that
this has been verified for all `n = 2..10^9`.

The conjecture is stated as the existence of `a, b, k, m` with `k, m > 0`, as in the sequence
definition. The ordering conditions `a ≤ b` and `k ≤ m` only remove double counting and do not
affect existence, so they are omitted.

Conventions: `C(k)` is Mathlib's `catalan k`. The indices `k, m` are positive, as in the entry;
since `C(0) = C(1) = 1`, this is the same set of Catalan numbers as with `k, m ≥ 0`.
-/

namespace Src.S_oeis_a303543

def Claim : Prop :=
    ∀ n : ℕ, 1 < n →
      ∃ a b k m : ℕ, 0 < k ∧ 0 < m ∧ a ^ 2 + b ^ 2 + catalan k + catalan m = n 

end Src.S_oeis_a303543


def cat : ℕ → ℕ
  | 0 => 1
  | n + 1 => cat n * (4 * n + 2) / (n + 2)

def A_list : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 11, 15, 16, 17, 19, 23, 31, 32, 33, 35, 39, 47, 63, 64, 65, 67, 71, 79, 95, 127, 128, 129, 131, 135, 143, 159, 191, 255, 256, 257, 259, 263, 271, 287, 319, 383, 511, 512, 513, 515, 519, 527, 543, 575, 639, 767, 1023, 1024, 1025, 1027, 1031, 1039, 1055, 1087, 1151, 1279]

def covers : Nat → List (Nat × Nat)
  | 1 => [(47, 800), (227, 1), (1439, 1), (151, 1), (71, 995), (311, 1), (3, 3), (7, 28), (31, 281), (43, 1505), (419, 14), (691, 385), (1091, 499), (1871, 786), (1879, 1882), (947, 491), (1279, 995)]
  | 2 => [(31, 281), (167, 837), (211, 2), (139, 2), (3, 3), (7, 28), (11, 44), (19, 152), (43, 1505), (67, 3819), (47, 800), (107, 368), (823, 232), (367, 283), (431, 0), (839, 157), (499, 119), (503, 228), (659, 298), (751, 38), (859, 387), (563, 350), (811, 619), (947, 491), (1231, 794), (1451, 1044), (1879, 1882)]
  | 3 => [(283, 5), (179, 5), (103, 5), (439, 5), (3, 3), (7, 28), (19, 152), (11, 44), (23, 391), (107, 368), (547, 279), (139, 2), (379, 130), (719, 547), (887, 897), (227, 1), (443, 310), (743, 880), (863, 107), (883, 500), (907, 586), (911, 1057), (967, 287), (1039, 15), (1087, 908), (1283, 1041), (1319, 195), (1459, 639), (1627, 531), (1867, 428)]
  | 4 => [(7, 28), (127, 14), (419, 14), (59, 1430), (571, 14), (3, 3), (19, 152), (11, 44), (71, 995), (131, 262), (139, 2), (223, 159), (859, 387), (367, 283), (683, 74), (911, 1057), (919, 328), (1051, 545), (1123, 483), (1259, 1702), (2027, 500), (1231, 794), (1823, 1027)]
  | 5 => [(3, 3), (7, 28), (191, 42), (347, 42), (307, 42), (31, 281), (47, 800), (59, 1430), (43, 1505), (151, 1), (107, 368), (1031, 570), (1931, 2105), (631, 503), (1523, 85)]
  | 7 => [(3, 3), (11, 44), (271, 158), (7, 28), (31, 281), (71, 995), (103, 5), (43, 1505), (47, 800), (3019, 2130), (223, 159), (431, 0), (739, 639), (907, 586), (1087, 908), (1151, 189), (1259, 1702), (1627, 531), (2063, 642), (2267, 1859), (2551, 551)]
  | 8 => [(11, 44), (347, 42), (83, 1181), (59, 1430), (599, 232), (811, 619), (3, 3), (7, 28), (19, 152), (31, 281), (43, 1505), (67, 3819), (263, 79), (379, 130), (619, 589), (103, 5), (467, 426), (491, 358), (1163, 9), (1291, 520), (2131, 1820), (823, 232), (1103, 49), (1187, 376)]
  | 9 => [(11, 44), (331, 228), (239, 321), (107, 368), (383, 266), (3, 3), (7, 28), (139, 2), (379, 130), (467, 426), (307, 42), (647, 0), (971, 313), (1091, 499), (443, 310), (499, 119), (503, 228), (547, 279), (1187, 376), (1303, 101), (1051, 545), (1823, 1027)]
  | 11 => [(7, 28), (19, 152), (443, 310), (167, 837), (719, 547), (3, 3), (23, 391), (11, 44), (31, 281), (59, 1430), (71, 995), (47, 800), (743, 880), (491, 358), (983, 481), (1171, 368), (1367, 393), (4027, 2362), (683, 74), (863, 107), (971, 313), (1019, 219), (2063, 642), (2383, 2302)]
  | 15 => [(3, 3), (19, 152), (23, 391), (1319, 195), (31, 281), (11, 44), (7, 28), (983, 481), (307, 42), (659, 298), (919, 328), (1399, 721), (1483, 1337)]
  | 16 => [(3, 3), (19, 152), (23, 391), (1439, 1), (7, 28), (43, 1505), (103, 5), (503, 228), (1019, 219), (463, 243), (479, 330), (331, 228), (467, 426), (499, 119), (967, 287), (1063, 913), (367, 283), (719, 547), (787, 268), (1171, 368), (1279, 995), (1327, 954), (1459, 639), (1627, 531), (1931, 2105), (2267, 1859)]
  | 17 => [(11, 44), (3, 3), (19, 152), (23, 391), (1231, 794), (7, 28), (619, 589), (647, 0), (1567, 1470), (739, 639), (947, 491), (1087, 908), (1447, 702)]
  | 19 => [(11, 44), (3, 3), (7, 28), (23, 391), (103, 5), (883, 500), (547, 279), (2027, 500), (863, 107), (1223, 576), (1871, 786)]
  | 23 => [(3, 3), (43, 1505), (223, 159), (463, 243), (83, 1181), (19, 152), (31, 281), (11, 44), (67, 3819), (307, 42), (283, 5), (491, 358), (1487, 22), (151, 1), (523, 0), (619, 589), (827, 506), (1103, 49), (383, 266), (823, 232), (839, 157), (1019, 219), (1447, 702), (1871, 786), (643, 351), (691, 385), (991, 780), (1279, 995), (1471, 90), (2383, 2302)]
  | 31 => [(7, 28), (11, 44), (19, 152), (43, 1505), (31, 281), (739, 639), (3, 3), (47, 800), (643, 351), (1451, 1044)]
  | 32 => [(7, 28), (19, 152), (31, 281), (43, 1505), (263, 79), (3, 3), (23, 391), (47, 800), (239, 321), (1571, 59)]
  | 33 => [(7, 28), (19, 152), (43, 1505), (479, 330), (599, 232), (3, 3), (11, 44), (47, 800), (907, 586), (563, 350), (2551, 551), (571, 14), (1499, 146)]
  | 35 => [(7, 28), (19, 152), (23, 391), (43, 1505), (271, 158), (67, 3819), (47, 800), (31, 281), (71, 995), (59, 1430), (1511, 586), (263, 79), (1531, 1092)]
  | 39 => [(11, 44), (7, 28), (23, 391), (43, 1505), (67, 3819), (3, 3), (31, 281), (839, 157), (719, 547), (991, 780), (4027, 2362)]
  | 47 => [(3, 3), (7, 28), (79, 0), (67, 3819), (487, 136), (563, 350), (23, 391), (71, 995), (283, 5), (431, 0), (383, 266), (443, 310), (643, 351), (787, 268), (1327, 954), (1427, 1123), (1543, 698), (2063, 642)]
  | 63 => [(11, 44), (23, 391), (79, 0), (67, 3819), (3, 3), (7, 28), (19, 152), (83, 1181), (43, 1505), (107, 368), (103, 5), (2383, 2302), (223, 159), (991, 780), (1579, 932), (2351, 618)]
  | 64 => [(11, 44), (23, 391), (79, 0), (251, 228), (67, 3819), (3, 3), (7, 28), (71, 995), (107, 368), (103, 5), (691, 385), (1063, 913), (1523, 85), (1091, 499), (1879, 1882)]
  | 65 => [(11, 44), (3, 3), (23, 391), (43, 1505), (79, 0), (67, 3819), (71, 995), (103, 5), (1567, 1470)]
  | 67 => [(11, 44), (3, 3), (7, 28), (19, 152), (43, 1505), (131, 262), (71, 995), (103, 5)]
  | 71 => [(11, 44), (3, 3), (19, 152), (43, 1505), (131, 262), (79, 0), (31, 281), (103, 5), (1423, 1093)]
  | 79 => [(11, 44), (3, 3), (7, 28), (43, 1505), (131, 262), (47, 800), (67, 3819), (103, 5), (727, 555), (691, 385), (947, 491), (1151, 189), (1283, 1041)]
  | 95 => [(11, 44), (3, 3), (7, 28), (131, 262), (71, 995), (47, 800), (59, 1430), (103, 5), (151, 1), (727, 555), (283, 5), (2351, 618), (199, 0), (643, 351), (787, 268), (1031, 570), (1451, 1044)]
  | 127 => [(3, 3), (7, 28), (11, 44), (19, 152), (23, 391), (47, 800), (167, 837), (179, 5), (239, 321)]
  | 128 => [(11, 44), (3, 3), (7, 28), (19, 152), (23, 391), (131, 262), (67, 3819), (179, 5), (1091, 499)]
  | 129 => [(11, 44), (3, 3), (7, 28), (19, 152), (23, 391), (131, 262), (67, 3819), (47, 800), (179, 5), (1223, 576), (1571, 59)]
  | 131 => [(3, 3), (7, 28), (19, 152), (23, 391), (163, 163), (67, 3819), (47, 800), (31, 281), (59, 1430), (1051, 545)]
  | 135 => [(3, 3), (23, 391), (163, 163), (79, 0), (199, 0), (7, 28), (47, 800), (43, 1505), (191, 42), (179, 5), (263, 79)]
  | 143 => [(3, 3), (19, 152), (163, 163), (79, 0), (199, 0), (751, 38), (7, 28), (191, 42), (151, 1), (179, 5), (1487, 22), (443, 310), (263, 79), (331, 228), (631, 503), (3019, 2130)]
  | 159 => [(3, 3), (7, 28), (23, 391), (43, 1505), (163, 163), (199, 0), (103, 5), (227, 1), (3019, 2130), (1559, 943), (1567, 1470)]
  | 191 => [(3, 3), (11, 44), (7, 28), (19, 152), (199, 0), (59, 1430), (71, 995), (103, 5)]
  | 255 => [(7, 28), (19, 152), (43, 1505), (67, 3819), (163, 163), (3, 3), (23, 391), (347, 42), (103, 5), (271, 158), (359, 132), (2131, 1820), (283, 5)]
  | 256 => [(7, 28), (19, 152), (43, 1505), (431, 0), (131, 262), (67, 3819), (3, 3), (23, 391), (359, 132), (271, 158), (347, 42), (643, 351), (1867, 428)]
  | 257 => [(3, 3), (7, 28), (19, 152), (431, 0), (131, 262), (67, 3819), (11, 44), (71, 995), (283, 5), (263, 79), (1567, 1470)]
  | 259 => [(11, 44), (3, 3), (7, 28), (19, 152), (163, 163), (131, 262), (67, 3819), (47, 800), (103, 5), (263, 79), (587, 360), (347, 42)]
  | 263 => [(3, 3), (7, 28), (19, 152), (431, 0), (163, 163), (67, 3819), (59, 1430), (523, 0), (47, 800), (103, 5), (359, 132), (271, 158), (967, 287)]
  | 271 => [(11, 44), (7, 28), (19, 152), (23, 391), (163, 163), (607, 265), (3, 3), (47, 800), (199, 0), (727, 555), (1427, 1123), (1483, 1337), (2383, 2302)]
  | 287 => [(3, 3), (7, 28), (19, 152), (23, 391), (43, 1505), (163, 163), (79, 0), (103, 5), (151, 1), (499, 119)]
  | 319 => [(11, 44), (3, 3), (7, 28), (19, 152), (23, 391), (163, 163), (67, 3819), (47, 800), (179, 5), (607, 265)]
  | 383 => [(11, 44), (3, 3), (7, 28), (23, 391), (43, 1505), (67, 3819), (103, 5), (151, 1), (263, 79)]
  | 511 => [(3, 3), (19, 152), (23, 391), (43, 1505), (131, 262), (7, 28), (31, 281), (59, 1430), (47, 800), (107, 368)]
  | 512 => [(11, 44), (23, 391), (43, 1505), (131, 262), (199, 0), (67, 3819), (523, 0), (7, 28), (31, 281), (47, 800), (587, 360)]
  | 513 => [(11, 44), (23, 391), (43, 1505), (131, 262), (199, 0), (67, 3819), (7, 28), (19, 152), (47, 800)]
  | 515 => [(3, 3), (11, 44), (7, 28), (23, 391), (67, 3819), (47, 800), (179, 5), (271, 158), (587, 360)]
  | 519 => [(3, 3), (7, 28), (23, 391), (647, 0), (67, 3819), (199, 0), (131, 262), (11, 44), (311, 1), (263, 79), (587, 360)]
  | 527 => [(3, 3), (7, 28), (19, 152), (23, 391), (79, 0), (199, 0), (179, 5), (223, 159), (311, 1), (379, 130), (607, 265)]
  | 543 => [(3, 3), (7, 28), (19, 152), (23, 391), (43, 1505), (199, 0), (79, 0), (11, 44), (283, 5), (491, 358), (631, 503)]
  | 575 => [(3, 3), (11, 44), (7, 28), (19, 152), (647, 0), (199, 0), (103, 5), (151, 1), (1039, 15)]
  | 639 => [(3, 3), (7, 28), (19, 152), (23, 391), (131, 262), (43, 1505), (67, 3819), (47, 800), (179, 5), (1223, 576)]
  | 767 => [(11, 44), (7, 28), (431, 0), (43, 1505), (131, 262), (79, 0), (3, 3), (23, 391), (107, 368), (487, 136), (547, 279), (683, 74)]
  | 1023 => [(3, 3), (7, 28), (19, 152), (11, 44), (23, 391), (79, 0), (47, 800), (103, 5), (211, 2)]
  | 1024 => [(11, 44), (3, 3), (7, 28), (19, 152), (23, 391), (43, 1505), (131, 262), (79, 0), (47, 800), (103, 5)]
  | 1025 => [(11, 44), (3, 3), (7, 28), (19, 152), (23, 391), (43, 1505), (79, 0), (47, 800), (103, 5), (359, 132)]
  | 1027 => [(11, 44), (3, 3), (7, 28), (19, 152), (131, 262), (103, 5), (151, 1)]
  | 1031 => [(11, 44), (3, 3), (19, 152), (23, 391), (43, 1505), (131, 262), (47, 800), (179, 5), (467, 426), (659, 298)]
  | 1039 => [(11, 44), (3, 3), (19, 152), (23, 391), (43, 1505), (131, 262), (71, 995), (179, 5)]
  | 1055 => [(11, 44), (7, 28), (19, 152), (23, 391), (43, 1505), (67, 3819), (3, 3), (71, 995)]
  | 1087 => [(11, 44), (3, 3), (43, 1505), (431, 0), (647, 0), (163, 163), (79, 0), (7, 28), (19, 152), (239, 321), (743, 880), (587, 360), (1307, 524)]
  | 1151 => [(11, 44), (3, 3), (19, 152), (43, 1505), (131, 262), (79, 0), (7, 28), (47, 800), (587, 360), (1367, 393)]
  | 1279 => [(11, 44), (3, 3), (7, 28), (19, 152), (23, 391), (43, 1505), (47, 800), (283, 5), (659, 298), (827, 506)]
  | _ => []

def n0 : Nat := 23607385606275724584289054704258252921453794405464874358793477327921083740853533329591352460686972505647701976328311335468198632709181575116614362860464157815753552833533300490260325357827293725481852572543887824090932010239239937332098215904767101169165658328053678189003667930184269164961385211049720177171234769245220499543705608628471073341460721250674422230113222938895526673968898377203169304924378206908428273451192367632690143115969220837059917298959349967503833044485588596705053695063175580903822347009166277805120982319913737618407408034694695201686011538399222411247985873125723589708118126034046787053063891971607549478473482196579560452486470142800052687825082517924113511535639490659110862417850902208294467640584844352073472483059837421893657823316636433473816457853097943149430754827

def targetBV (ci8 cj8 : ℕ) : Bool :=
  let s := (ci8 + cj8) % 8
  (s == 1) || (s == 2) || (s == 3) || (s == 6) || (s == 7)

def blockBV (ca2 cj p r : ℕ) : Bool :=
  let p2 := p * p
  let s := (ca2 + cj % p2) % p2
  ((s % p) == (r % p)) && (s != r)

def resCheckAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, n, c =>
      (((n == 0) || (A_list.contains n) || (c % 8 == 0) || (c % 8 == 4)) &&
        resCheckAux fuel (n + 1) (c * (4 * n + 2) / (n + 2)))

def resCheck : Bool := resCheckAux 1336 0 1

def coverCheckAux (alist : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, j, cj =>
      let cj8 := cj % 8
      (alist.all (fun a =>
          (j == 0) || (!targetBV a.2.1 cj8) ||
            a.2.2.any (fun opt => blockBV opt.2.2 cj opt.1 opt.2.1)) &&
        coverCheckAux alist fuel (j + 1) (cj * (4 * j + 2) / (j + 2)))

def coverCheck : Bool :=
  coverCheckAux
    (A_list.map (fun a =>
      let ca := cat a
      (a, ca % 8, (covers a).map (fun opt => (opt.1, opt.2, ca % (opt.1 * opt.1))))))
    1336 0 1

def twoRes (s : ℕ) : ℕ := (11 - s % 8) % 8

lemma cat_eq_centralBinom_div : ∀ n : ℕ, cat n = n.centralBinom / (n + 1) := by
  intro n
  induction n with
  | zero => simp [cat, Nat.centralBinom_zero]
  | succ n ih =>
      have hsucc := Nat.succ_mul_centralBinom_succ n
      have hdiv : (n + 1).centralBinom = (4 * n + 2) * (n.centralBinom / (n + 1)) := by
        have h := congrArg (· / (n + 1)) hsucc
        rw [Nat.mul_div_cancel_left _ (Nat.succ_pos n)] at h
        rw [Nat.mul_div_assoc _ (Nat.succ_dvd_centralBinom n)] at h
        have e : 2 * (2 * n + 1) = 4 * n + 2 := by ring
        rw [e] at h
        exact h
      calc
        cat (n + 1) = cat n * (4 * n + 2) / (n + 2) := rfl
        _ = (n.centralBinom / (n + 1)) * (4 * n + 2) / (n + 2) := by rw [ih]
        _ = (4 * n + 2) * (n.centralBinom / (n + 1)) / (n + 2) := by rw [Nat.mul_comm]
        _ = (n + 1).centralBinom / (n + 2) := by rw [hdiv]

lemma cat_eq : ∀ n : ℕ, cat n = catalan n := by
  intro n
  rw [cat_eq_centralBinom_div n, catalan_eq_centralBinom_div n]

lemma cat_pos : ∀ n : ℕ, 0 < cat n := by
  intro n
  induction n with
  | zero => simp [cat]
  | succ n ih =>
      have h1 : 1 ≤ cat n := ih
      have h2 : n + 2 ≤ 4 * n + 2 := by omega
      have hprod : n + 2 ≤ cat n * (4 * n + 2) := by
        calc
          n + 2 ≤ 4 * n + 2 := h2
          _ = 1 * (4 * n + 2) := by rw [Nat.one_mul]
          _ ≤ cat n * (4 * n + 2) := Nat.mul_le_mul_right _ h1
      exact Nat.div_pos hprod (Nat.succ_pos _)

lemma cat_le_succ : ∀ n : ℕ, cat n ≤ cat (n + 1) := by
  intro n
  have h2 : n + 2 ≤ 4 * n + 2 := by omega
  have hmul : cat n * (n + 2) ≤ cat n * (4 * n + 2) :=
    Nat.mul_le_mul_left _ h2
  have := (Nat.le_div_iff_mul_le (Nat.succ_pos (n + 1))).mpr hmul
  exact this

lemma cat_mono : Monotone cat := monotone_nat_of_le_succ cat_le_succ

lemma catalan_mono : Monotone catalan := by
  intro a b h
  rw [← cat_eq a, ← cat_eq b]
  exact cat_mono h

lemma one_lt_n0 : 1 < n0 := by decide

set_option maxRecDepth 1000000 in
lemma n0_lt_cat1336 : n0 < cat 1336 := by decide

set_option maxRecDepth 1000000 in
lemma two_cat1335_lt_n0 : 2 * cat 1335 < n0 := by decide



lemma contains_iff : ∀ (l : List ℕ) (a : ℕ), l.contains a = true ↔ a ∈ l := by
  intro l a
  exact List.contains_iff

lemma cat_succ_rfl : ∀ n : ℕ, cat (n + 1) = cat n * (4 * n + 2) / (n + 2) := by
  intro n
  rfl

lemma cat_succ_rw : ∀ n : ℕ, cat (n + 1) = cat n * (4 * n + 2) / (n + 2) := by
  intro n
  rw [cat]

lemma resCheckAux_spec : ∀ (fuel n c : ℕ),
    c = cat n →
    resCheckAux fuel n c = true →
    ∀ m < fuel,
      n + m ∈ A_list ∨ cat (n + m) % 8 = 0 ∨ cat (n + m) % 8 = 4 ∨ n + m = 0 := by
  intro fuel
  induction fuel with
  | zero => intro n c hc h m hm; omega
  | succ fuel ih =>
      intro n c hc h m hm
      rw [resCheckAux] at h
      have h' := Bool.and_eq_true_iff.mp h
      have ok := h'.1
      have hrec := h'.2
      cases m with
      | zero =>
          have hflat : n = 0 ∨ n ∈ A_list ∨ c % 8 = 0 ∨ c % 8 = 4 := by
            simpa only [Bool.or_eq_true_iff, beq_iff_eq, List.contains_iff, or_assoc] using ok
          rcases hflat with hn0 | hmem | h0 | h4
          · right; right; right; exact hn0
          · left; exact hmem
          · right; left; simpa [Nat.add_zero, hc] using h0
          · right; right; left; simpa [Nat.add_zero, hc] using h4
      | succ m =>
          have hm' : m < fuel := by omega
          have hc' : c * (4 * n + 2) / (n + 2) = cat (n + 1) := by
            rw [hc]
            exact (cat_succ_rfl n).symm
          have := ih (n + 1) (c * (4 * n + 2) / (n + 2)) hc' hrec m hm'
          have e : n + 1 + m = n + (m + 1) := by omega
          rw [e] at this
          exact this

lemma res_class_of (h : resCheck = true) : ∀ n, 0 < n → n ≤ 1335 →
    n ∈ A_list ∨ cat n % 8 = 0 ∨ cat n % 8 = 4 := by
  intro n hn0 hn
  have := resCheckAux_spec 1336 0 1 rfl h n (by omega)
  have e : 0 + n = n := Nat.zero_add n
  rw [e] at this
  rcases this with hmem | h0 | h4 | hz
  · exact Or.inl hmem
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h4)
  · omega

lemma coverCheckAux_spec : ∀ (fuel j cj : ℕ) (alist : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))),
    cj = cat j →
    coverCheckAux alist fuel j cj = true →
    ∀ x ∈ alist, ∀ j', j ≤ j' → j' < j + fuel → j' ≠ 0 →
      targetBV x.2.1 (cat j' % 8) = true →
        ∃ opt ∈ x.2.2, blockBV opt.2.2 (cat j') opt.1 opt.2.1 = true := by
  intro fuel
  induction fuel with
  | zero => intro j cj alist hc h x hx j' hle hlt hj0 ht; omega
  | succ fuel ih =>
      intro j cj alist hc h x hx j' hle hlt hj0 ht
      rw [coverCheckAux] at h
      have h' := Bool.and_eq_true_iff.mp h
      have hall := h'.1
      have hrec := h'.2
      by_cases hj' : j' = j
      · subst hj'
        have hpx := List.all_eq_true.mp hall x hx
        have ht' : targetBV x.2.1 (cj % 8) = true := by rwa [hc]
        have hany : x.2.2.any (fun opt => blockBV opt.2.2 cj opt.1 opt.2.1) = true := by
          simpa [hj0, ht'] using hpx
        have := List.any_eq_true.mp hany
        rcases this with ⟨opt, hopt, hblock⟩
        exact ⟨opt, hopt, by rwa [← hc]⟩
      · have hlt' : j + 1 ≤ j' := by omega
        have hlt2 : j' < (j + 1) + fuel := by omega
        have hc' : cj * (4 * j + 2) / (j + 2) = cat (j + 1) := by
          rw [hc]
          exact (cat_succ_rfl j).symm
        exact ih (j + 1) (cj * (4 * j + 2) / (j + 2)) alist hc' hrec x hx j' hlt' hlt2 hj0 ht

lemma targetBV_iff (ci cj : ℕ) :
    targetBV (ci % 8) (cj % 8) = true ↔
      (ci + cj) % 8 = 1 ∨ (ci + cj) % 8 = 2 ∨ (ci + cj) % 8 = 3 ∨
        (ci + cj) % 8 = 6 ∨ (ci + cj) % 8 = 7 := by
  dsimp [targetBV]
  have h : ((ci % 8) + (cj % 8)) % 8 = (ci + cj) % 8 := (Nat.add_mod ci cj 8).symm
  rw [h]
  simp [Bool.or_eq_true_iff, beq_iff_eq, or_assoc]

lemma blockBV_iff (ca cj p r : ℕ) :
    blockBV (ca % (p * p)) cj p r = true ↔
      (ca + cj) % p = r % p ∧ (ca + cj) % (p * p) ≠ r := by
  dsimp [blockBV]
  have hmod : (ca % (p * p) + cj % (p * p)) % (p * p) = (ca + cj) % (p * p) :=
    (Nat.add_mod ca cj (p * p)).symm
  rw [hmod]
  have hdiv : ((ca + cj) % (p * p)) % p = (ca + cj) % p :=
    Nat.mod_mod_of_dvd _ (dvd_mul_left p p)
  rw [hdiv]
  simp [Bool.and_eq_true_iff, beq_iff_eq]

lemma cover_lemma (h : coverCheck = true) : ∀ a ∈ A_list, ∀ j ≤ 1335, j ≠ 0 →
    targetBV (cat a % 8) (cat j % 8) = true →
      ∃ opt ∈ covers a, blockBV (cat a % (opt.1 * opt.1)) (cat j) opt.1 opt.2 = true := by
  intro a ha j hj hj0 ht
  unfold coverCheck at h
  have hx : (fun a =>
        let ca := cat a
        (a, ca % 8, (covers a).map (fun opt => (opt.1, opt.2, ca % (opt.1 * opt.1))))) a ∈
      A_list.map (fun a =>
        let ca := cat a
        (a, ca % 8, (covers a).map (fun opt => (opt.1, opt.2, ca % (opt.1 * opt.1))))) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hspec := coverCheckAux_spec 1336 0 1 _ rfl h _ hx j (Nat.zero_le _) (by omega) hj0 ht
  rcases hspec with ⟨opt, hopt, hblock⟩
  rcases List.mem_map.mp hopt with ⟨opt0, hopt0, rfl⟩
  exact ⟨opt0, hopt0, hblock⟩

lemma not_ss_of_dvd_not_sq {d p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : p ∣ d) (hp2 : ¬ p ^ 2 ∣ d) (hd0 : d ≠ 0) :
    ¬ ∃ a b : ℕ, d = a ^ 2 + b ^ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  have hiff := Nat.eq_sq_add_sq_iff.mp h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hd0⟩) hp4
  have h1 : 1 ≤ padicValNat p d := (padicValNat_dvd_iff_le hd0).mp (by simpa using hdvd)
  have h2 : ¬ 2 ≤ padicValNat p d := by
    intro hle
    apply hp2
    exact (padicValNat_dvd_iff_le hd0).mpr hle
  have hv : padicValNat p d = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h2)) h1
  rw [hv] at hiff
  exact (by decide : ¬ Even 1) hiff

lemma sq_mod8 (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h : a % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h8 : a % 8 <;>
    have hp := Nat.pow_mod a 2 8 <;>
    rw [hp, h8] <;> decide

lemma sum_sq_mod8 (a b : ℕ) :
    (a ^ 2 + b ^ 2) % 8 = 0 ∨ (a ^ 2 + b ^ 2) % 8 = 1 ∨
      (a ^ 2 + b ^ 2) % 8 = 2 ∨ (a ^ 2 + b ^ 2) % 8 = 4 ∨
      (a ^ 2 + b ^ 2) % 8 = 5 := by
  have ha := sq_mod8 a
  have hb := sq_mod8 b
  rw [Nat.add_mod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;> decide

lemma not_ss_mod8 {d : ℕ} (h : d % 8 = 3 ∨ d % 8 = 6 ∨ d % 8 = 7) :
    ¬ ∃ a b : ℕ, d = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, rfl⟩
  have hs := sum_sq_mod8 a b
  rcases h with h | h | h <;> simp [h] at hs

lemma target_mem_A
    (hres : ∀ n, 0 < n → n ≤ 1335 → n ∈ A_list ∨ cat n % 8 = 0 ∨ cat n % 8 = 4)
    {i j : ℕ} (hi0 : 0 < i) (hi : i ≤ 1335) (hj0 : 0 < j) (hj : j ≤ 1335)
    (ht : (cat i + cat j) % 8 = 1 ∨ (cat i + cat j) % 8 = 2 ∨
      (cat i + cat j) % 8 = 3 ∨ (cat i + cat j) % 8 = 6 ∨
      (cat i + cat j) % 8 = 7) :
    i ∈ A_list ∨ j ∈ A_list := by
  by_cases hiA : i ∈ A_list
  · exact Or.inl hiA
  · by_cases hjA : j ∈ A_list
    · exact Or.inr hjA
    · have hri := hres i hi0 hi
      have hrj := hres j hj0 hj
      have hri' : cat i % 8 = 0 ∨ cat i % 8 = 4 := by
        rcases hri with h | h | h
        · exact absurd h hiA
        · exact Or.inl h
        · exact Or.inr h
      have hrj' : cat j % 8 = 0 ∨ cat j % 8 = 4 := by
        rcases hrj with h | h | h
        · exact absurd h hjA
        · exact Or.inl h
        · exact Or.inr h
      have hsum : (cat i + cat j) % 8 = 0 ∨ (cat i + cat j) % 8 = 4 := by
        rw [Nat.add_mod]
        rcases hri' with hri' | hri' <;> rcases hrj' with hrj' | hrj' <;> rw [hri', hrj'] <;> decide
      rcases ht with ht | ht | ht | ht | ht <;> rcases hsum with hsum | hsum <;> omega

def allOpts : List (ℕ × ℕ) := [(3, 3), (7, 28), (11, 44), (19, 152), (23, 391), (31, 281), (47, 800), (43, 1505), (59, 1430), (67, 3819), (167, 837), (71, 995), (107, 368), (79, 0), (139, 2), (83, 1181), (151, 1), (163, 163), (127, 14), (103, 5), (239, 321), (131, 262), (211, 2), (191, 42), (227, 1), (199, 0), (347, 42), (179, 5), (443, 310), (599, 232), (419, 14), (223, 159), (331, 228), (1439, 1), (263, 79), (283, 5), (271, 158), (431, 0), (487, 136), (571, 14), (307, 42), (463, 243), (311, 1), (479, 330), (563, 350), (811, 619), (587, 360), (719, 547), (251, 228), (359, 132), (1231, 794), (523, 0), (643, 351), (379, 130), (383, 266), (439, 5), (467, 426), (491, 358), (499, 119), (547, 279), (607, 265), (647, 0), (1091, 499), (1567, 1470), (367, 283), (503, 228), (619, 589), (631, 503), (659, 298), (683, 74), (691, 385), (727, 555), (739, 639), (743, 880), (787, 268), (823, 232), (839, 157), (947, 491), (971, 313), (991, 780), (1019, 219), (1051, 545), (1087, 908), (1223, 576), (1319, 195), (1627, 531), (2063, 642), (2383, 2302), (3019, 2130), (751, 38), (827, 506), (859, 387), (863, 107), (883, 500), (887, 897), (907, 586), (911, 1057), (967, 287), (983, 481), (1031, 570), (1039, 15), (1063, 913), (1103, 49), (1151, 189), (1171, 368), (1187, 376), (1259, 1702), (1279, 995), (1283, 1041), (1327, 954), (1367, 393), (1427, 1123), (1447, 702), (1451, 1044), (1459, 639), (1483, 1337), (1487, 22), (1523, 85), (1571, 59), (1823, 1027), (1867, 428), (1871, 786), (1879, 1882), (1931, 2105), (2027, 500), (2131, 1820), (2267, 1859), (2351, 618), (2551, 551), (4027, 2362), (919, 328), (1123, 483), (1163, 9), (1291, 520), (1303, 101), (1307, 524), (1399, 721), (1423, 1093), (1471, 90), (1499, 146), (1511, 586), (1531, 1092), (1543, 698), (1559, 943), (1579, 932)]


def primeGo (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if p < d * d then true
      else if p % d == 0 then false
      else primeGo p fuel (d + 1)

def primeCheck (p : ℕ) : Bool :=
  if p < 2 then false else primeGo p p 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma allOpts_props : ∀ opt ∈ allOpts,
    primeCheck opt.1 = true ∧ opt.1 % 4 = 3 ∧ n0 % (opt.1 * opt.1) = opt.2 := by decide

lemma primeGo_spec : ∀ (fuel d p : ℕ),
    2 ≤ d →
    Nat.sqrt p < d + fuel →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ p) →
    primeGo p fuel d = true →
    ∀ m, 2 ≤ m → m ≤ Nat.sqrt p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
      intro d p hd hf hinv h m hm hms
      exact hinv m hm (lt_of_le_of_lt hms hf)
  | succ fuel ih =>
      intro d p hd hf hinv h m hm hms
      rw [primeGo] at h
      by_cases hstop : p < d * d
      · have hsq : Nat.sqrt p < d := Nat.sqrt_lt.mpr hstop
        exact hinv m hm (lt_of_le_of_lt hms hsq)
      · by_cases hdvd : p % d = 0
        · simp [hstop, hdvd] at h
        · have hrec : primeGo p fuel (d + 1) = true := by simpa [hstop, hdvd] using h
          have hf' : Nat.sqrt p < (d + 1) + fuel := by omega
          have hinv' : ∀ m, 2 ≤ m → m < d + 1 → ¬ m ∣ p := by
            intro m hm hmlt
            by_cases hmd : m = d
            · subst hmd
              intro hdvd'
              exact hdvd (Nat.dvd_iff_mod_eq_zero.mp hdvd')
            · exact hinv m hm (by omega)
          exact ih (d + 1) p (by omega) hf' hinv' hrec m hm hms

lemma primeGo_true : ∀ (fuel d p : ℕ),
    2 ≤ d → Nat.sqrt p < d + fuel → p.Prime → primeGo p fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d p hd hf hp; rw [primeGo]
  | succ fuel ih =>
      intro d p hd hf hp
      rw [primeGo]
      by_cases hstop : p < d * d
      · simp [hstop]
      · have hle : d * d ≤ p := by omega
        have hsq : d ≤ Nat.sqrt p := Nat.le_sqrt.mpr hle
        have hp2 := Nat.Prime.two_le hp
        have hlt : Nat.sqrt p < p := Nat.sqrt_lt_self (by omega)
        have hdlt : d < p := by omega
        have hdvd : p % d ≠ 0 := by
          intro hmod
          have hdiv : d ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod
          have := (Nat.prime_def_lt.mp hp).2 d hdlt hdiv
          omega
        simp [hstop, hdvd]
        apply ih (d + 1) p (by omega) (by omega) hp

lemma primeCheck_iff (p : ℕ) : primeCheck p = true ↔ p.Prime := by
  unfold primeCheck
  by_cases hp : p < 2
  · simp [hp]
    exact fun h => absurd (Nat.Prime.two_le h) (by omega)
  · have hp2 : 2 ≤ p := by omega
    simp [hp]
    constructor
    · intro h
      rw [Nat.prime_def_le_sqrt]
      refine ⟨hp2, primeGo_spec p 2 p (le_refl 2) ?_ ?_ h⟩
      · have := Nat.sqrt_le_self p
        omega
      · intro m hm hmlt
        omega
    · intro hprime
      exact primeGo_true p 2 p (le_refl 2) (by have := Nat.sqrt_le_self p; omega) hprime

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cover_opts_subset : ∀ a ∈ A_list, ∀ opt ∈ covers a, opt ∈ allOpts := by decide

lemma n0_mod8 : n0 % 8 = 3 := by decide

lemma target_or_twoBlock {s : ℕ} (hs : s ≤ n0) :
    ((n0 - s) % 8 = 3 ∨ (n0 - s) % 8 = 6 ∨ (n0 - s) % 8 = 7) ∨
      s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨ s % 8 = 6 ∨ s % 8 = 7 := by
  have hlt : s % 8 < 8 := Nat.mod_lt _ (by decide)
  have hn0 := n0_mod8
  have hsub : (n0 - s) % 8 = (11 - s % 8) % 8 := by omega
  rw [hsub]
  interval_cases h : s % 8 <;> simp [h]

lemma cover_opt_props : ∀ a ∈ A_list, ∀ opt ∈ covers a,
    opt.1.Prime ∧ opt.1 % 4 = 3 ∧ n0 % (opt.1 * opt.1) = opt.2 := by
  intro a ha opt hopt
  have hsub := cover_opts_subset a ha opt hopt
  have hp := allOpts_props opt hsub
  exact ⟨(primeCheck_iff opt.1).mp hp.1, hp.2.1, hp.2.2⟩

lemma block_contradiction (hcover : coverCheck = true)
    {a j : ℕ} (ha : a ∈ A_list) (hj : j ≤ 1335) (hj0 : j ≠ 0)
    (hs : cat a + cat j ≤ n0)
    (ht : targetBV (cat a % 8) (cat j % 8) = true)
    (hrep : ∃ x y : ℕ, n0 - (cat a + cat j) = x ^ 2 + y ^ 2) : False := by
  rcases cover_lemma hcover a ha j hj hj0 ht with ⟨opt, hopt, hblock⟩
  have hb := (blockBV_iff (cat a) (cat j) opt.1 opt.2).mp hblock
  have hprops := cover_opt_props a ha opt hopt
  let p := opt.1
  let r := opt.2
  let s := cat a + cat j
  have hp2 : p ^ 2 = p * p := by rw [pow_two]
  have hdvd : p ∣ n0 - s := by
    have hn0mod : n0 % p = r % p := by
      have h1 := congrArg (· % p) hprops.2.2
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left p p)] at h1
    have hmodEq : s ≡ n0 [MOD p] := by rw [Nat.ModEq, hb.1, hn0mod]
    exact (Nat.modEq_iff_dvd' hs).mp hmodEq
  have hp2not : ¬ p ^ 2 ∣ n0 - s := by
    intro hdiv
    have hdiv' : p * p ∣ n0 - s := by rwa [← hp2]
    have hmodEq : s ≡ n0 [MOD p * p] := (Nat.modEq_iff_dvd' hs).mpr hdiv'
    have hsr : s % (p * p) = r := by rw [Nat.ModEq] at hmodEq; rw [hmodEq, hprops.2.2]
    exact hb.2 hsr
  have hd0 : n0 - s ≠ 0 := by
    intro hz
    apply hp2not
    rw [hz]
    exact dvd_zero _
  exact not_ss_of_dvd_not_sq hprops.1 hprops.2.1 hdvd hp2not hd0 hrep

theorem disproof_of (hres : resCheck = true) (hcover : coverCheck = true) :
    ¬ Src.S_oeis_a303543.Claim := by
  intro hclaim
  obtain ⟨a, b, k, m, hk, hm, heq⟩ := hclaim n0 one_lt_n0
  have hcat_bound : ∀ t, 1336 ≤ t → n0 < catalan t := by
    intro t ht
    have hmono := catalan_mono ht
    have h1336 := n0_lt_cat1336
    rw [cat_eq 1336] at h1336
    exact lt_of_lt_of_le h1336 hmono
  have hk1335 : k ≤ 1335 := by
    by_contra h
    have ht : 1336 ≤ k := by omega
    have hlt := hcat_bound k ht
    have hle : catalan k ≤ n0 := by
      rw [← heq]
      omega
    exact absurd hle (not_le_of_gt hlt)
  have hm1335 : m ≤ 1335 := by
    by_contra h
    have ht : 1336 ≤ m := by omega
    have hlt := hcat_bound m ht
    have hle : catalan m ≤ n0 := by
      rw [← heq]
      omega
    exact absurd hle (not_le_of_gt hlt)
  have hsk : catalan k = cat k := (cat_eq k).symm
  have hsm : catalan m = cat m := (cat_eq m).symm
  rw [hsk, hsm] at heq
  have hs' : cat k + cat m ≤ n0 := by omega
  have hrep_eq : a ^ 2 + b ^ 2 = n0 - (cat k + cat m) := by omega
  rcases target_or_twoBlock hs' with h2 | ht
  · have hrep : ∃ x y : ℕ, n0 - (cat k + cat m) = x ^ 2 + y ^ 2 := ⟨a, b, hrep_eq.symm⟩
    exact not_ss_mod8 h2 hrep
  · have hresclass := res_class_of hres
    have hA := target_mem_A hresclass hk hk1335 hm hm1335 ht
    rcases hA with hkA | hmA
    · have htBV : targetBV (cat k % 8) (cat m % 8) = true :=
        (targetBV_iff (cat k) (cat m)).mpr ht
      exact block_contradiction hcover hkA hm1335 (Nat.ne_of_gt hm) hs' htBV
        ⟨a, b, hrep_eq.symm⟩
    · have ht' : (cat m + cat k) % 8 = 1 ∨ (cat m + cat k) % 8 = 2 ∨
          (cat m + cat k) % 8 = 3 ∨ (cat m + cat k) % 8 = 6 ∨
          (cat m + cat k) % 8 = 7 := by rwa [Nat.add_comm]
      have htBV : targetBV (cat m % 8) (cat k % 8) = true :=
        (targetBV_iff (cat m) (cat k)).mpr ht'
      have hs'' : cat m + cat k ≤ n0 := by rwa [Nat.add_comm]
      have hrep' : ∃ x y : ℕ, n0 - (cat m + cat k) = x ^ 2 + y ^ 2 := by
        rw [Nat.add_comm (cat m) (cat k)]
        exact ⟨a, b, hrep_eq.symm⟩
      exact block_contradiction hcover hmA hk1335 (Nat.ne_of_gt hk) hs'' htBV hrep'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma resCheck_true : resCheck = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma coverCheck_true : coverCheck = true := by decide

theorem Task.claim_fails : ¬ Src.S_oeis_a303543.Claim :=
  disproof_of resCheck_true coverCheck_true

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303543.main) := Task.claim_fails
