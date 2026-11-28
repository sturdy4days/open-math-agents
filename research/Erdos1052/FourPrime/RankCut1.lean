import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut1

def scenario : Scenario := ⟨true,false,false,false⟩

def values : Array ℕ := #[
  1000000000000, 1248239880090, 1308386211634, 1339976254765, 1367025872631, 1381902746041, 1394137812285, 1411135832482,
  1420208205605, 1428240426518, 1435346793972, 1443078073644, 1447856015366, 1454417272664, 1458496854112, 1463149573938,
  1466613687095, 1470690827737, 1475286928057, 1478916958316, 1481632378038, 1484241967882, 1487346255599, 1490859952191,
  1494214463695, 1495813850759, 1498380696592, 1500825374358, 1503651095951, 1505918193370, 1507225708950, 1508907241365,
  1510514346514, 1511683688602, 1514702603907, 1515792374933, 1517904411527, 1520627329660, 1521615654083, 1522892607525,
  1524135655875, 1525941781040, 1526816949572, 1528514717625, 1529339951958, 1530409494911, 1531966537013, 1533235124807,
  1533727007060, 1534691557013, 1536090412477, 1536774980074, 1537886924854, 1538535614148, 1538958542036, 1539992118881,
  1541197753251, 1542176706524, 1542942535045, 1543876337485, 1544241955301, 1545309688873, 1546007105631, 1546858647183,
  1548021683961, 1548672920886, 1549307280307, 1550084320435, 1550844366111, 1551439271958, 1552165338734, 1552450953885,
  1552589633580, 1553273912566, 1553808688351, 1554202597784, 1554842891519, 1555345179668, 1555838618959, 1556078417061,
  1556667713129, 1557016011496, 1557468358704, 1558021899836, 1558457624676, 1558883645405, 1559301368886, 1559710846486,
  1560214288526, 1560705425073, 1560994759140, 1561562934856, 1562211325279, 1562482731432, 1562837481631, 1563187851143,
  1563359620299, 1563863609874, 1564192075580, 1564514747876, 1564910958478, 1564987758229, 1565215890203, 1565438728847,
  1565731909075, 1565874564485, 1566225816106, 1566569109301, 1566839281648, 1567169139617, 1567427674453, 1567617451546,
  1567928213706, 1568110580689, 1568350040601, 1568641816972, 1568928605592, 1569041124255, 1569207226971, 1569477258342,
  1569688844092, 1569947677820, 1570048894718, 1570247743797, 1570442197348, 1570680301217, 1571006865565, 1571189939384,
  1571413541207, 1571545007903, 1571673367757, 1571840847393, 1572003896464, 1572123080979, 1572201320205, 1572354918577,
  1572541566739, 1572723857090, 1572795892150, 1572900969058, 1573038046170, 1573137849795, 1573267768467, 1573394377017,
  1573487596089, 1573639535945, 1573816369379, 1573873577442, 1574013661826, 1574122934464, 1574202670627, 1574331978489,
  1574407227054, 1574505262690, 1574648514128, 1574717933878, 1574785626692, 1574895512709, 1574959276081, 1575021337342,
  1575141799286, 1575219083318, 1575275500264, 1575329902095, 1575382493325, 1575467748119, 1575516716273, 1575596038255,
  1575626675560, 1575656273978, 1575755370965, 1575823642821, 1575876005700, 1575913673483, 1575961718603, 1576030652661,
  1576052489751, 1576073443208, 1576123593893, 1576161452219, 1576197541171, 1576231529367, 1576263843059, 1576294526672,
  1576330265982, 1576369799500, 1576400755185, 1576417694539, 1576433068667, 1576433068667, 1576441864993, 1576453357525,
  1576460251593, 1576478984226, 1576486713190, 1576502278629, 1576511644440, 1576515771495, 1576518777231, 1576522448243,
  1576522910688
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1576522910688 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1576522910688/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1576522910688/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut1
