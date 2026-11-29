import Lean

/-! Exact determinant and incidence checks for 52 integer points. The bits in
a point's mask label the prescribed 21 anchor lines. Coordinates and masks
are fixed literals; the Lean kernel reduces all ordered-by-index triples. -/
namespace SparsePencilSample
structure Row where
  x : Int
  y : Int
  mask : Nat
deriving Inhabited, DecidableEq

def rows : Array Row := #[
  ⟨1, 1, 16513⟩,
  ⟨2, 8, 33026⟩,
  ⟨3, 27, 66052⟩,
  ⟨4, 64, 132104⟩,
  ⟨5, 125, 264208⟩,
  ⟨6, 216, 528416⟩,
  ⟨7, 343, 1056832⟩,
  ⟨-1, 1, 127⟩,
  ⟨-2, 4, 16256⟩,
  ⟨-3, 9, 2080768⟩,
  ⟨3, 1, 1⟩,
  ⟨5, 1, 1⟩,
  ⟨8, 22, 2⟩,
  ⟨11, 29, 2⟩,
  ⟨7, 53, 4⟩,
  ⟨11, 79, 4⟩,
  ⟨9, 127, 8⟩,
  ⟨14, 190, 8⟩,
  ⟨17, 373, 16⟩,
  ⟨23, 497, 16⟩,
  ⟨13, 431, 32⟩,
  ⟨20, 646, 32⟩,
  ⟨15, 685, 64⟩,
  ⟨23, 1027, 64⟩,
  ⟨4, -2, 128⟩,
  ⟨10, -8, 128⟩,
  ⟨14, 20, 256⟩,
  ⟨18, 24, 256⟩,
  ⟨13, 73, 512⟩,
  ⟨18, 96, 512⟩,
  ⟨10, 124, 1024⟩,
  ⟨16, 184, 1024⟩,
  ⟨12, 246, 2048⟩,
  ⟨19, 367, 2048⟩,
  ⟨22, 640, 4096⟩,
  ⟨30, 852, 4096⟩,
  ⟨16, 682, 8192⟩,
  ⟨25, 1021, 8192⟩,
  ⟨17, -31, 16384⟩,
  ⟨21, -39, 16384⟩,
  ⟨22, 4, 32768⟩,
  ⟨32, 2, 32768⟩,
  ⟨9, 45, 65536⟩,
  ⟨27, 99, 65536⟩,
  ⟨32, 284, 131072⟩,
  ⟨39, 339, 131072⟩,
  ⟨21, 357, 262144⟩,
  ⟨29, 473, 262144⟩,
  ⟨24, 630, 524288⟩,
  ⟨33, 837, 524288⟩,
  ⟨27, 1011, 1048576⟩,
  ⟨37, 1345, 1048576⟩]

def aligned (p q r : Row) : Bool :=
  (q.x-p.x)*(r.y-p.y) == (q.y-p.y)*(r.x-p.x)

def shareSpoke (p q r : Row) : Bool := p.mask &&& q.mask &&& r.mask != 0

def indices : List Nat := List.range rows.size

def tripleAt (i : Nat) : Bool :=
  (List.range i).all fun j => (List.range j).all fun k =>
    aligned rows[i]! rows[j]! rows[k]! == shareSpoke rows[i]! rows[j]! rows[k]!

def inSpoke (i s : Nat) : Bool := rows[i]!.mask.testBit s

def structureCheck : Bool :=
  rows.size == 52 && (indices.map (fun i => (rows[i]!.x, rows[i]!.y))).eraseDups.length == 52 &&
  (List.range 7).all (fun i => rows[i]!.x == ((i+1 : Nat) : Int) &&
    rows[i]!.y == (((i+1 : Nat) : Int)^3) &&
    (List.range 21).all fun s => inSpoke i s == (s%7 == i)) &&
  (List.range 3).all (fun j => (List.range 21).all fun s =>
    inSpoke (7+j) s == (s/7 == j)) &&
  (List.range 21).all (fun s => (indices.filter fun i => inSpoke i s).length == 4) &&
  indices.all (fun i => rows[i]!.mask < 2^21)

def through : Nat → Bool
  | 0 => true
  | n+1 => through n && tripleAt n

private theorem step (i : Nat) (prev : through i = true) (checked : tripleAt i = true) :
    through (i+1) = true := by rw [through, prev, checked]; rfl

private theorem zero_rows : through 0 = true := rfl
private theorem rows_1 : through 1 = true := step 0 zero_rows (by decide +kernel)
private theorem rows_2 : through 2 = true := step 1 rows_1 (by decide +kernel)
private theorem rows_3 : through 3 = true := step 2 rows_2 (by decide +kernel)
private theorem rows_4 : through 4 = true := step 3 rows_3 (by decide +kernel)
private theorem rows_5 : through 5 = true := step 4 rows_4 (by decide +kernel)
private theorem rows_6 : through 6 = true := step 5 rows_5 (by decide +kernel)
private theorem rows_7 : through 7 = true := step 6 rows_6 (by decide +kernel)
private theorem rows_8 : through 8 = true := step 7 rows_7 (by decide +kernel)
private theorem rows_9 : through 9 = true := step 8 rows_8 (by decide +kernel)
private theorem rows_10 : through 10 = true := step 9 rows_9 (by decide +kernel)
private theorem rows_11 : through 11 = true := step 10 rows_10 (by decide +kernel)
private theorem rows_12 : through 12 = true := step 11 rows_11 (by decide +kernel)
private theorem rows_13 : through 13 = true := step 12 rows_12 (by decide +kernel)
private theorem rows_14 : through 14 = true := step 13 rows_13 (by decide +kernel)
private theorem rows_15 : through 15 = true := step 14 rows_14 (by decide +kernel)
private theorem rows_16 : through 16 = true := step 15 rows_15 (by decide +kernel)
private theorem rows_17 : through 17 = true := step 16 rows_16 (by decide +kernel)
private theorem rows_18 : through 18 = true := step 17 rows_17 (by decide +kernel)
private theorem rows_19 : through 19 = true := step 18 rows_18 (by decide +kernel)
private theorem rows_20 : through 20 = true := step 19 rows_19 (by decide +kernel)
private theorem rows_21 : through 21 = true := step 20 rows_20 (by decide +kernel)
private theorem rows_22 : through 22 = true := step 21 rows_21 (by decide +kernel)
private theorem rows_23 : through 23 = true := step 22 rows_22 (by decide +kernel)
private theorem rows_24 : through 24 = true := step 23 rows_23 (by decide +kernel)
private theorem rows_25 : through 25 = true := step 24 rows_24 (by decide +kernel)
private theorem rows_26 : through 26 = true := step 25 rows_25 (by decide +kernel)
private theorem rows_27 : through 27 = true := step 26 rows_26 (by decide +kernel)
private theorem rows_28 : through 28 = true := step 27 rows_27 (by decide +kernel)
private theorem rows_29 : through 29 = true := step 28 rows_28 (by decide +kernel)
private theorem rows_30 : through 30 = true := step 29 rows_29 (by decide +kernel)
private theorem rows_31 : through 31 = true := step 30 rows_30 (by decide +kernel)
private theorem rows_32 : through 32 = true := step 31 rows_31 (by decide +kernel)
private theorem rows_33 : through 33 = true := step 32 rows_32 (by decide +kernel)
private theorem rows_34 : through 34 = true := step 33 rows_33 (by decide +kernel)
private theorem rows_35 : through 35 = true := step 34 rows_34 (by decide +kernel)
private theorem rows_36 : through 36 = true := step 35 rows_35 (by decide +kernel)
private theorem rows_37 : through 37 = true := step 36 rows_36 (by decide +kernel)
private theorem rows_38 : through 38 = true := step 37 rows_37 (by decide +kernel)
private theorem rows_39 : through 39 = true := step 38 rows_38 (by decide +kernel)
private theorem rows_40 : through 40 = true := step 39 rows_39 (by decide +kernel)
private theorem rows_41 : through 41 = true := step 40 rows_40 (by decide +kernel)
private theorem rows_42 : through 42 = true := step 41 rows_41 (by decide +kernel)
private theorem rows_43 : through 43 = true := step 42 rows_42 (by decide +kernel)
private theorem rows_44 : through 44 = true := step 43 rows_43 (by decide +kernel)
private theorem rows_45 : through 45 = true := step 44 rows_44 (by decide +kernel)
private theorem rows_46 : through 46 = true := step 45 rows_45 (by decide +kernel)
private theorem rows_47 : through 47 = true := step 46 rows_46 (by decide +kernel)
private theorem rows_48 : through 48 = true := step 47 rows_47 (by decide +kernel)
private theorem rows_49 : through 49 = true := step 48 rows_48 (by decide +kernel)
private theorem rows_50 : through 50 = true := step 49 rows_49 (by decide +kernel)
private theorem rows_51 : through 51 = true := step 50 rows_50 (by decide +kernel)
private theorem rows_52 : through 52 = true := step 51 rows_51 (by decide +kernel)

theorem incidence_certificate : through 52 = true ∧ structureCheck = true := by
  exact ⟨rows_52, by decide +kernel⟩

#print axioms incidence_certificate
end SparsePencilSample
