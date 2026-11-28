import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut9

def scenario : Scenario := ⟨true,false,false,true⟩

def values : Array ℕ := #[
  1000000000000, 1281667329696, 1334652771174, 1366877001476, 1394469655025, 1409645189700, 1422125881505, 1437169459655,
  1446409206303, 1454589611281, 1461827082003, 1468393111822, 1473254870061, 1478859709174, 1483007850665, 1487738762501,
  1491261092352, 1495406752016, 1499296884524, 1502253912593, 1505012180987, 1507662949532, 1510816222163, 1513773941257,
  1517180010414, 1518803979490, 1521410276833, 1523892528430, 1526761680363, 1528610594812, 1529937813102, 1531211032851,
  1532841893296, 1534028519919, 1536709233984, 1537446994237, 1539235145293, 1541996327919, 1542998541020, 1544293439172,
  1545553955771, 1547078654765, 1547965945860, 1549687230873, 1550523896097, 1551339784969, 1552658012876, 1553943734826,
  1554442260676, 1555419838303, 1556837587383, 1557531401079, 1558434684176, 1558874809696, 1559303328623, 1560350569188,
  1561572141851, 1562364312485, 1562945890353, 1563702739660, 1564073052726, 1565154498094, 1565860871051, 1566723348069,
  1567901320521, 1568395088397, 1569037526310, 1569824461952, 1570440505799, 1571042928749, 1571631950970, 1571921148188,
  1572061567146, 1572754428076, 1573160044016, 1573558859254, 1574077653862, 1574586155754, 1575085699320, 1575328463934,
  1575925050108, 1576159868908, 1576617777825, 1577178124866, 1577619207040, 1578050465787, 1578473325271, 1578887837489,
  1579397469461, 1579894644641, 1580187536134, 1580666941299, 1581229650351, 1581504360597, 1581863429516, 1582218064419,
  1582391924689, 1582816541171, 1583148987651, 1583475570508, 1583876582904, 1583954313415, 1584185210189, 1584410749481,
  1584707482847, 1584851867141, 1585207375686, 1585554829355, 1585760096002, 1586027293006, 1586288938860, 1586480999589,
  1586795501231, 1586980062684, 1587222404080, 1587458267122, 1587690432829, 1587804297031, 1587972386064, 1588245646569,
  1588459762539, 1588668815695, 1588771239573, 1588972459867, 1589169232215, 1589410175400, 1589693724064, 1589878975517,
  1590105237047, 1590238267515, 1590368154188, 1590495116851, 1590618646764, 1590739242593, 1590818408282, 1590973825477,
  1591162683818, 1591347132744, 1591420020801, 1591490851345, 1591629548553, 1591730531743, 1591829264797, 1591957367081,
  1592051685956, 1592174468683, 1592353384929, 1592411266810, 1592553001161, 1592663560854, 1592744236181, 1592875067082,
  1592951201953, 1593050392291, 1593170950346, 1593217574111, 1593263206483, 1593374381836, 1593438893369, 1593501682820,
  1593623558191, 1593701749027, 1593739593426, 1593794632911, 1593847840573, 1593916914381, 1593949941941, 1594030191973,
  1594061187728, 1594091132441, 1594191388842, 1594260459467, 1594300118027, 1594338226197, 1594386833027, 1594456573017,
  1594478665413, 1594499863844, 1594540276980, 1594578577674, 1594615088319, 1594649473660, 1594682164932, 1594713207076,
  1594749363992, 1594789359451, 1594820676847, 1594837814134, 1594853367906, 1594853367906, 1594862267015, 1594873893835,
  1594880868459, 1594899819980, 1594907639256, 1594920992298, 1594928552668, 1594932727935, 1594935768785, 1594939482682,
  1594939950529
]

def w (j : ℕ) := values.getD j 0

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def verifiedRow (j : ℕ) : Prop := rankRunList scenario (w j) (primeRow j) ≤ w (j+1)

instance (j : ℕ) : Decidable (verifiedRow j) := inferInstanceAs (Decidable (rankRunList scenario (w j) (primeRow j) ≤ w (j+1)))

theorem band0 : ∀ k : Fin 10, verifiedRow (0+k.val) := by decide +kernel
theorem band1 : ∀ k : Fin 10, verifiedRow (10+k.val) := by decide +kernel
theorem band2 : ∀ k : Fin 10, verifiedRow (20+k.val) := by decide +kernel
theorem band3 : ∀ k : Fin 10, verifiedRow (30+k.val) := by decide +kernel
theorem band4 : ∀ k : Fin 10, verifiedRow (40+k.val) := by decide +kernel
theorem band5 : ∀ k : Fin 10, verifiedRow (50+k.val) := by decide +kernel
theorem band6 : ∀ k : Fin 10, verifiedRow (60+k.val) := by decide +kernel
theorem band7 : ∀ k : Fin 10, verifiedRow (70+k.val) := by decide +kernel
theorem band8 : ∀ k : Fin 10, verifiedRow (80+k.val) := by decide +kernel
theorem band9 : ∀ k : Fin 10, verifiedRow (90+k.val) := by decide +kernel
theorem band10 : ∀ k : Fin 10, verifiedRow (100+k.val) := by decide +kernel
theorem band11 : ∀ k : Fin 10, verifiedRow (110+k.val) := by decide +kernel
theorem band12 : ∀ k : Fin 10, verifiedRow (120+k.val) := by decide +kernel
theorem band13 : ∀ k : Fin 10, verifiedRow (130+k.val) := by decide +kernel
theorem band14 : ∀ k : Fin 10, verifiedRow (140+k.val) := by decide +kernel
theorem band15 : ∀ k : Fin 10, verifiedRow (150+k.val) := by decide +kernel
theorem band16 : ∀ k : Fin 10, verifiedRow (160+k.val) := by decide +kernel
theorem band17 : ∀ k : Fin 10, verifiedRow (170+k.val) := by decide +kernel
theorem band18 : ∀ k : Fin 10, verifiedRow (180+k.val) := by decide +kernel
theorem band19 : ∀ k : Fin 10, verifiedRow (190+k.val) := by decide +kernel

theorem compressed (i : Fin 200) : rankRunList scenario (w i) (primeRow i) ≤ w (i.val+1) := by
  apply of_ten_bands (P:=verifiedRow)
  intro j
  fin_cases j
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19

theorem verified (j : Fin 200) : rankRunList scenario (w j) (candidateBlock j) ≤ w (j.val+1) := by
  rw [← primeRows_certified j]
  exact compressed j

theorem certificate : (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) < 2 := by
  have bound := rankJoin scenario w 200 (fun j hj => verified ⟨j,hj⟩)
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1594939950529 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1594939950529/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1594939950529/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut9
