module

public import R4.Binary

@[expose] public section
noncomputable section
namespace R4.Binary
open Sharp Finset
variable {w : Word 2} {v : Bool} {C : Clock 2} {k : ℕ}

def L (w : Word 2) (v : Bool) (i j : ℕ) := 1 + X w v i j + X w v j i

theorem east2 (hw : w 0 ≠ w 1) (v : Bool) (i j : ℕ) :
    X w v (i+1) j = 2 + X w v i j + 2 * X w v j i := by
  rw [east,D,half hw]; ring

theorem inside (hi : i ≤ k) (hj : j ≤ k) (s t : Bool) :
    Inside (2*k+2) (coord k i s) (coord k j t) := by
  unfold Inside coord; split_ifs <;> omega

def gap (C : Clock 2) (x y : ℤ) := |C.φ x y 0 - C.φ x y 1|

theorem site (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+2) C) (i j : ℕ)
    (hi : i ≤ k) (hj : j ≤ k) (s t : Bool) :
    let x := termX C v k i j s t
    let y := termY C v k i j s t
    (1+x+y ≤ gap C (coord k i s) (coord k j t)) ∧
    (∀ R, HeadBound (2*k+2) C R → 2+2*(x+y) ≤ R) ∧
    (i < k → 2+x+2*y ≤ termX C v k (i+1) j s t) ∧
    (j < k → 2+2*x+y ≤ termY C v k i (j+1) s t) := by
  have hin := inside hi hj s t
  have hx : Inside (2*k+2) (coord k i s-step s) (coord k j t) := by
    unfold Inside coord step; split_ifs <;> omega
  have hy : Inside (2*k+2) (coord k i s) (coord k j t-step t) := by
    unfold Inside coord step; split_ifs <;> omega
  obtain ⟨p,q,u,z⟩ := localPair hw hg _ _ _ s t (axis_eq v s t i j k) hin hx hy
  have ex : axis v s t (i+1) j = !(axis v s t i j) := by
    unfold axis thru; rw [Nat.succ_add,toggle]; split <;> rfl
  have ey : axis v s t i (j+1) = !(axis v s t i j) := by
    unfold axis thru; rw [← Nat.add_assoc,toggle]; split <;> rfl
  simp only [termX,termY,ex,ey,nextCoord]
  refine ⟨p,fun R hr => q.trans (hr _ _ hin _ _ _ hin _),?_,?_⟩
  · intro h; apply u; rw [← nextCoord]; exact inside h hj s t
  · intro h; apply z; rw [← nextCoord]; exact inside hi h s t

theorem propagate (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+2) C)
    (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    4 * X w v i j ≤ four (termX C v k i j) ∧
    4 * X w v j i ≤ four (termY C v k i j) := by
  constructor
  · cases i with
    | zero => simp [X,seamX]
    | succ i =>
      obtain ⟨a,b⟩ := propagate hw hg i j (by omega) hj
      have p (s t : Bool) := (site hw hg i j (by omega) hj s t).2.2.1 hi
      rw [east2 hw]; unfold four at a b ⊢
      linarith only [a,b,p false false,p false true,p true false,p true true]
  · cases j with
    | zero => simp [X,seamY]
    | succ j =>
      obtain ⟨a,b⟩ := propagate hw hg i j hi (by omega)
      have p (s t : Bool) := (site hw hg i j hi (by omega) s t).2.2.2 hj
      rw [east2 hw]; unfold four at a b ⊢
      linarith only [a,b,p false false,p false true,p true false,p true true]
termination_by i+j

theorem corner (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+2) C)
    {R : ℝ} (hr : HeadBound (2*k+2) C R) : 2 * L w v k k ≤ R := by
  obtain ⟨a,b⟩ := propagate hw hg k k le_rfl le_rfl
  have p (s t : Bool) := (site hw hg k k le_rfl le_rfl s t).2.1 R hr
  unfold four at a b
  unfold L
  linarith only [a,b,p false false,p false true,p true false,p true true]

theorem areaSum (k : ℕ) (f : ℤ → ℤ → ℝ) :
    ∑ p ∈ board (2*k+2), f p.1 p.2 =
      ∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
        four (fun s t => f (coord k i s) (coord k j t)) := by
  have e : board (2*k+2) = (box k).image (embed k) := by
    refine Subset.antisymm (cover le_rfl) ?_
    intro p hp
    obtain ⟨⟨⟨i,j⟩,s,t⟩,h,rfl⟩ := mem_image.mp hp
    simp [box] at h
    exact Ant.member.mpr (inside (by omega : i ≤ k) (by omega : j ≤ k) s t)
  rw [e,sum_image (inject k).injOn,box,sum_product,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Fintype.sum_prod_type,embed,four]
  ring
end R4.Binary
