import DesignCover
import GramNormalize
import NearScaling
import SharpEnergy
import SharpTrace

/-! The real scalar, row-width-three, overlap-one specialization of Theorem 1.4
of Dvir–Garg–Oliveira–Solymosi, "Rank bounds for design matrices with block
entries and geometric applications" (arXiv:1610.08923). The proof uses a
replicated row cover and an elementary approximate logarithmic scaling. -/
namespace SharpDesign
open Finset Matrix RealDesign
open scoped Classical BigOperators

theorem design_rank_two (E I : Type) [Fintype E] [Fintype I]
    (A:Matrix E I ℝ) (k:ℕ)
    (width:∀e,(univ.filter fun i=>A e i≠0).card≤3)
    (degree:∀i,k≤(univ.filter fun e=>A e i≠0).card)
    (overlap:∀i j:I,i≠j→(univ.filter fun e=>A e i≠0∧A e j≠0).card≤1) :
    k*Fintype.card I ≤ (k+2)*A.rank := by
  by_cases hk0:k=0
  · simp [hk0]
  by_cases hn0:Fintype.card I=0
  · simp [hn0]
  have hk:=Nat.pos_of_ne_zero hk0
  have knpos : (0:ℝ)<k := by exact_mod_cast hk
  have npos : (0:ℝ)<Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero hn0
  obtain ⟨rep,anchor,_,pairs⟩ := design_cover A k width degree overlap
  let D:=A.submatrix rep id
  have bound : (k:ℝ)*(Fintype.card I:ℝ) ≤ ((k:ℝ)+2)*(A.rank:ℝ) := by
    refine le_of_forall_pos_le_add fun error positive=>?_
    obtain ⟨ε,ep,slack⟩ := exists_pos_mul_lt positive ((A.rank:ℝ)*(Fintype.card I:ℝ))
    obtain ⟨r,c,rpos,cpos,rows,cols⟩ := near_scaling D Prod.fst anchor hk (cover_fiber k) ε ep
    let B:Matrix (I×Fin k) I ℝ := fun e i=>r e*D e i*c i
    have nz (e:I×Fin k) (i:I) : B e i≠0 ↔ A (rep e) i≠0 := by
      simp [B,D,(rpos e).ne',(cpos i).ne']
    have energy := sharp_gram_energy B rows
      (fun e=>by simpa only [nz] using width (rep e))
      (fun i j ne=>by simpa only [nz] using pairs i j ne)
    have nr : (Fintype.card (I×Fin k):ℝ)=(k:ℝ)*(Fintype.card I:ℝ) := by simp [mul_comm]
    have total_pos : (0:ℝ)<Fintype.card (I×Fin k) := nr ▸ mul_pos knpos npos
    have tr := approximate_trace_bound B k ε ep.le rows cols nr energy total_pos
    have br : B.rank ≤ A.rank := by
      have identity : B=diagonal r*D*diagonal c := by
        ext e i
        simp [B,diagonal_mul,mul_diagonal]
      rw [identity]
      exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (A.rank_submatrix_le rep id))
    have rr : (B.rank:ℝ)≤A.rank := by exact_mod_cast br
    have adjusted := tr.trans (mul_le_mul_of_nonneg_right rr (by positivity))
    linarith only [slack,adjusted]
  exact_mod_cast bound

#print axioms design_rank_two
end SharpDesign
