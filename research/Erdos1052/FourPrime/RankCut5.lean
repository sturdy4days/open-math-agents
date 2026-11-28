import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut5

def scenario : Scenario := ⟨true,false,true,false⟩

def values : Array ℕ := #[
  1000000000000, 1336350930446, 1379850852577, 1413166358014, 1437499944325, 1453143762870, 1463519800094, 1481363759925,
  1488914156800, 1495715919744, 1503158018942, 1511254553582, 1514977744674, 1521843177891, 1526111886268, 1530980303372,
  1534605010720, 1538023260070, 1542021214436, 1545815448332, 1548653699481, 1550703567232, 1553295651955, 1556362469420,
  1559864364954, 1561534022788, 1563671597934, 1565716234793, 1568664131497, 1570553424183, 1571917059394, 1573236491939,
  1574912112810, 1576131307465, 1578879588730, 1579637594590, 1581838590228, 1583966999811, 1584996491548, 1585993683427,
  1587288237501, 1588851742698, 1589762991779, 1591530753671, 1592390009919, 1593503646893, 1595124881127, 1596445768957,
  1596703948956, 1597459362339, 1598915430009, 1599627995939, 1600785418478, 1601460638708, 1601900864049, 1602760439059,
  1603807115508, 1604621621965, 1605418459965, 1606390073387, 1606580956576, 1607691793138, 1608417363686, 1609303280843,
  1610339916836, 1610847049593, 1611342455230, 1612150608502, 1612782199941, 1613400865219, 1614004973274, 1614301967584,
  1614446172400, 1615157713665, 1615713795390, 1616123398522, 1616657071347, 1617179328413, 1617692384828, 1617941716320,
  1618554440385, 1618916585667, 1619386916346, 1619848134966, 1620301150467, 1620744076771, 1621069325332, 1621495023399,
  1621914380089, 1622424939077, 1622725715122, 1623316359861, 1623894135618, 1624176258051, 1624545015310, 1624818762087,
  1624997303487, 1625434817186, 1625776214985, 1626111591280, 1626440953207, 1626520772612, 1626757874400, 1626911992613,
  1627140393211, 1627214695004, 1627579706233, 1627936447282, 1628146607004, 1628420946040, 1628689585546, 1628886779955,
  1629209688056, 1629335912897, 1629584722285, 1629827550034, 1630125525000, 1630242432515, 1630415014159, 1630695578251,
  1630915417019, 1631130396204, 1631235557645, 1631442156108, 1631644187744, 1631891570802, 1632182759968, 1632372962786,
  1632605271790, 1632741857872, 1632830996098, 1633004992773, 1633174386479, 1633298208752, 1633379492456, 1633499213589,
  1633654656441, 1633844031074, 1633918865606, 1633991587678, 1634133988792, 1634237668737, 1634338793869, 1634437109381,
  1634533945058, 1634691779700, 1634844725591, 1634904152028, 1635020699740, 1635134207665, 1635189220066, 1635323537475,
  1635401701262, 1635503534921, 1635602817008, 1635674923981, 1635745237168, 1635859376849, 1635925608487, 1635990072125,
  1636094342765, 1636174617422, 1636233217509, 1636289724503, 1636344350832, 1636432904693, 1636466777442, 1636549168055,
  1636580990587, 1636611734042, 1636714664670, 1636785577676, 1636826126593, 1636865251252, 1636902605431, 1636962497058,
  1636985178405, 1637006941956, 1637059031545, 1637098353533, 1637135837741, 1637162261833, 1637187336917, 1637219206469,
  1637256327124, 1637290429633, 1637322581637, 1637340175631, 1637356143911, 1637356143911, 1637365280181, 1637377216855,
  1637384377353, 1637400480550, 1637408508192, 1637422347149, 1637432074878, 1637433376475, 1637436498356, 1637440311220,
  1637440762870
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1637440762870 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1637440762870/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1637440762870/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut5
