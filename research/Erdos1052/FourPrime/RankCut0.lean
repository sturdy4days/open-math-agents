import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut0

def scenario : Scenario := ⟨false,false,false,false⟩

def values : Array ℕ := #[
  1000000000000, 1215508256566, 1301281981964, 1338453228756, 1372860491935, 1396947786552, 1409316058311, 1428732224641,
  1443552807158, 1455014765549, 1463772299459, 1475691031650, 1481814267763, 1490736868050, 1495912090948, 1503547322507,
  1508884228462, 1515590713807, 1521889555331, 1526369875067, 1529860898110, 1533891357776, 1537728015738, 1542574503541,
  1546615196368, 1548270672471, 1551460804077, 1554999132367, 1558910867406, 1561261281551, 1562616848846, 1565665140605,
  1568174745411, 1570199434337, 1573730561200, 1575609436644, 1578537512547, 1581369198379, 1583429511385, 1585086582884,
  1586705853394, 1588894235090, 1590413846466, 1592480091900, 1593627392931, 1594741895267, 1596908954628, 1598495915670,
  1599776984822, 1600783073133, 1602971256968, 1603922430847, 1605545938005, 1606451199067, 1606892796262, 1608616158816,
  1610084091633, 1611513590453, 1612712070707, 1614078048428, 1614460291277, 1615761551305, 1616670696674, 1617739955092,
  1619129123633, 1619979671524, 1620810421004, 1621948950119, 1622904963323, 1623684067657, 1624596481433, 1625193637858,
  1625631304345, 1626491737818, 1627332420787, 1628017769750, 1628822781309, 1629741961930, 1630515389985, 1630892129608,
  1631509758070, 1632115842396, 1632707979881, 1633521412388, 1634205806240, 1634764957596, 1635421150729, 1636064871638,
  1636803421655, 1637422034429, 1637827115843, 1638522392370, 1639396961356, 1639681777127, 1640241461341, 1640700960612,
  1640881247210, 1641674356469, 1642191646237, 1642699864442, 1643198869216, 1643604651660, 1643923859232, 1644157903472,
  1644618107166, 1644918438718, 1645287421191, 1645720438190, 1646145636171, 1646492190066, 1646900625618, 1647166604128,
  1647624322400, 1647943626611, 1648258349214, 1648564991753, 1648866392412, 1649043263290, 1649333653351, 1649674326842,
  1649952189347, 1650278703597, 1650438871702, 1650699686449, 1650954918405, 1651255731623, 1651647660065, 1651888437794,
  1652217080852, 1652447066169, 1652672018528, 1652936076898, 1653150506177, 1653360365351, 1653566218881, 1653727766308,
  1653924073925, 1654154102703, 1654342417876, 1654489423841, 1654669074429, 1654809270603, 1654980150735, 1655113335080,
  1655243666689, 1655498894814, 1655684926969, 1655775504556, 1655952126773, 1656095660203, 1656207675331, 1656343719233,
  1656475639865, 1656630040787, 1656831176527, 1656928692336, 1657023565830, 1657208300450, 1657297828934, 1657406211554,
  1657554219743, 1657655821890, 1657734702226, 1657811085460, 1657903389665, 1657993110234, 1658062112282, 1658161978150,
  1658226464512, 1658272944765, 1658377237720, 1658463555804, 1658518664717, 1658597985476, 1658673620096, 1658770585097,
  1658839795907, 1658872844978, 1658936149398, 1658986044712, 1659052310994, 1659097052300, 1659147633537, 1659195750627,
  1659240686284, 1659289322336, 1659321906338, 1659345603955, 1659361786844, 1659366806297, 1659385269051, 1659405742144,
  1659412998975, 1659439325836, 1659450430664, 1659471429081, 1659481287801, 1659488554249, 1659492730167, 1659497352133,
  1659497838917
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1659497838917 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1659497838917/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1659497838917/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut0
