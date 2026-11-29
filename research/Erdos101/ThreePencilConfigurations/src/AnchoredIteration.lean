import AnchoredStep

/-!
# Any fixed number of additional centers

Starting from a prescribed general-position set of centers, the common
neighbors retain at least one quarter of their density divided by d at
each extension. The size threshold may depend on the requested number of
extensions and the two original density denominators.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.Erdos101Pencils

theorem many_centers (d e b t : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∃ N : ℕ, ∀ S B W : Finset ℝ², N ≤ S.card → B.card = b → B ⊆ S → W ⊆ S \ B →
      NonCollinearFor 5 (S : Set ℝ²) → NonCollinearFor 3 (B : Set ℝ²) →
      (∀ p ∈ W, ¬onCenterPair B p) → (∀ p ∈ W, ∀ c ∈ B, rich S p c) →
      S.card ≤ e*W.card → ∀ k : ℕ, S.card ≤ d*k → (∀ p ∈ W, k ≤ (S.filter (rich S p)).card) →
      ∃ C ⊆ S, B ⊆ C ∧ C.card = b+t ∧ NonCollinearFor 3 (C : Set ℝ²) ∧
        ∃ V ⊆ W, V ⊆ S \ C ∧ (∀ p ∈ V, ¬onCenterPair C p) ∧ (∀ p ∈ V, ∀ c ∈ C, rich S p c) ∧
          S.card ≤ ((4*d)^t * e) * V.card := by
  classical
  induction t with
  | zero =>
    refine ⟨1,?_⟩
    intro S B W _ sz bs ws cap gp old edges dense k _ _
    exact ⟨B,bs,Subset.rfl,by simpa using sz,gp,W,Subset.rfl,ws,old,edges,by simpa using dense⟩
  | succ t ih =>
    obtain ⟨M,ih⟩ := ih
    let D := (4*d)^t*e
    let L := (b+t) + 2*(b+t).choose 2
    refine ⟨M + D*(8*d*(b+t)+1) + 2*d*L + 1,?_⟩
    intro S B W sn sz bs ws cap gp old edges dense k degree all
    obtain ⟨C,cs,bc,cc,cgp,Y,yw,ys,yoff,yedges,yden⟩ :=
      ih S B W (by omega) sz bs ws cap gp old edges dense k degree all
    change S.card ≤ D*Y.card at yden
    have spos : 0 < S.card := by omega
    have ypos : Y.Nonempty := card_pos.mp (by by_contra! h; rw [show Y.card=0 by omega] at yden; omega)
    have room : 2*(d*L) < S.card := by
      rw [←Nat.mul_assoc]
      omega
    have enough : L < k := by
      by_contra! h
      have small := degree.trans (Nat.mul_le_mul_left d h)
      omega
    have limit : C.card + 2*C.card.choose 2 < k := cc ▸ enough
    obtain ⟨q,qs,qc,_,cgp',V,vy,vs,voff,vedges,step⟩ :=
      anchored_step cs ys cap cgp yoff yedges k limit ypos (fun p hp => all p (yw hp))
    change (k-(C.card+2*C.card.choose 2))*Y.card ≤ S.card*(V.card+2*C.card) at step
    rw [cc] at step
    change (k-L)*Y.card ≤ S.card*(V.card+2*(b+t)) at step
    have Dpos : 0<D := by dsimp [D]; positivity
    have manyY : 8*d*(b+t)+1 ≤ Y.card := by
      apply Nat.le_of_mul_le_mul_left (c:=D) _ Dpos
      exact (show D*(8*d*(b+t)+1) ≤ S.card by omega).trans yden
    have balance : d*k=d*L+d*(k-L) := by rw [←Nat.mul_add]; congr 1; omega
    have sk : S.card ≤ 2*d*(k-L) := by
      rw [Nat.mul_assoc]
      omega
    have keep : Y.card ≤ 2*d*(V.card+2*(b+t)) := by
      apply Nat.le_of_mul_le_mul_left (c:=S.card) _ spos
      calc
        S.card * Y.card ≤ (2*d*(k-L))*Y.card := Nat.mul_le_mul_right _ sk
        _ = (2*d)*((k-L)*Y.card) := by ring
        _ ≤ (2*d)*(S.card*(V.card+2*(b+t))) := Nat.mul_le_mul_left _ step
        _ = _ := by ring
    have clean : Y.card ≤ 4*d*V.card := by nlinarith only [manyY,keep]
    refine ⟨insert q C, insert_subset qs cs, bc.trans (subset_insert ..), ?_,cgp',
      V,vy.trans yw,vs,voff,vedges,?_⟩
    · rw [card_insert_of_notMem qc,cc]; omega
    · calc
        S.card ≤ D*Y.card := yden
        _ ≤ D*(4*d*V.card) := Nat.mul_le_mul_left _ clean
        _ = _ := by dsimp [D]; rw [pow_succ]; ring

end OMA.Erdos101Pencils

#print axioms OMA.Erdos101Pencils.many_centers
