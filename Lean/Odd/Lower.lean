module

public import Area
public import Axes

@[expose] public section
noncomputable section
namespace R4.Odd
open Finset
variable {w : Word 2} {v : Bool} {C : Clock 2} {k : ℕ}

theorem site (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C)
    (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (s t : Bool) :
    let x := tx C v k i j s t
    let y := ty C v k i j s t
    (1+x+y ≤ Binary.gap C (coord k i s) (coord k j t)) ∧
    (∀ R, HeadBound (2*k+3) C R → 2+2*(x+y) ≤ R) ∧
    (i < k → 2+x+2*y ≤ tx C v k (i+1) j s t) ∧
    (j < k → 2+2*x+y ≤ ty C v k i (j+1) s t) := by
  have hin := inside hi hj s t
  have hx : Inside (2*k+3) (coord k i s-step s) (coord k j t) := by
    unfold Inside coord step; split_ifs <;> omega
  have hy : Inside (2*k+3) (coord k i s) (coord k j t-step t) := by
    unfold Inside coord step; split_ifs <;> omega
  obtain ⟨p,q,u,z⟩ := Binary.localPair hw hg _ _ _ s t rfl hin hx hy
  simp only [tx,ty,H,V,nextCoord,flipX,flipY]
  refine ⟨p,fun R hr => q.trans (hr _ _ hin _ _ _ hin _),?_,?_⟩
  · intro h; apply u; rw [← nextCoord]; exact inside h hj s t
  · intro h; apply z; rw [← nextCoord]; exact inside hi h s t

def A (C : Clock 2) (v : Bool) (k i j : ℕ) := four (tx C v k i j)
def B (C : Clock 2) (v : Bool) (k i j : ℕ) := four (ty C v k i j)
def D (C : Clock 2) (v : Bool) (k i j : ℕ) := 4+A C v k i j+B C v k i j

theorem advanceX (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C)
    (i j : ℕ) (hi : i < k) (hj : j ≤ k) :
    2 * D C v k i j ≤ A C v k i j + A C v k (i+1) j := by
  have p (s t : Bool) := (site hw hg i j hi.le hj s t).2.2.1 hi
  unfold D A B four
  linarith only [p false false,p false true,p true false,p true true]

theorem advanceY (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C)
    (i j : ℕ) (hi : i ≤ k) (hj : j < k) :
    2 * D C v k i j ≤ B C v k i j + B C v k i (j+1) := by
  have p (s t : Bool) := (site hw hg i j hi hj.le s t).2.2.2 hj
  unfold D A B four
  linarith only [p false false,p false true,p true false,p true true]

theorem start (j : ℕ) : X 0 j + X 0 (j+1) = 2 := by
  rw [zeroX,zeroX]
  split_ifs <;> first | norm_num1; done | omega

theorem boundary (i : ℕ) : L (i+1) 0 = L i 0 + 4 := by
  unfold L; rw [east]
  linarith only [start i]

theorem square (i j : ℕ) :
    L (i+1) (j+1) = 4 + L (i+1) j + L i (j+1) + 3 * L i j := by
  unfold L
  linarith only [east i j,east j i,east i (j+1),east j (i+1)]

-- Pointwise control of L suffices, even though neither component of the
-- transverse edge score is individually minimized by the construction.
theorem propagate (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C)
    (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    4 * L i j ≤ D C v k i j := by
  match i,j with
  | 0,0 =>
    have h := center hw hg
    unfold D A B
    norm_num [L,zeroX]; linarith only [h]
  | i+1,0 =>
    rw [boundary]
    have p := propagate hw hg i 0 (by omega) hj
    have q := advanceX hw hg i 0 hi hj
    have r : 8 ≤ B C v k i 0 + B C v k (i+1) 0 := edgeY hw hg i hi
    unfold D at p q ⊢
    linarith only [p,q,r]
  | 0,j+1 =>
    have e : L 0 (j+1) = L 0 j + 4 := by
      have h := boundary j; unfold L at h ⊢; linarith only [h]
    rw [e]
    have p := propagate hw hg 0 j hi (by omega)
    have q := advanceY hw hg 0 j hi hj
    have r : 8 ≤ A C v k 0 j + A C v k 0 (j+1) := edgeX hw hg j hj
    unfold D at p q ⊢
    linarith only [p,q,r]
  | i+1,j+1 =>
    rw [square]
    have p := propagate hw hg i j (by omega) (by omega)
    have q := propagate hw hg (i+1) j hi (by omega)
    have r := propagate hw hg i (j+1) (by omega) hj
    have a := advanceX hw hg i j hi (by omega)
    have b := advanceX hw hg i (j+1) hi hj
    have c := advanceY hw hg i j (by omega) hj
    have d := advanceY hw hg (i+1) j hi hj
    unfold D at p q r a b c d ⊢
    linarith only [p,q,r,a,b,c,d]
termination_by i+j

theorem corner (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C)
    {R : ℝ} (hr : HeadBound (2*k+3) C R) : headCost k ≤ R := by
  have a := propagate hw hg k k le_rfl le_rfl
  have p (s t : Bool) := (site hw hg k k le_rfl le_rfl s t).2.1 R hr
  unfold D A B four at a
  unfold headCost
  linarith only [a,p false false,p false true,p true false,p true true]

theorem fieldLower (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C) :
    area k ≤ Binary.fieldCost (2*k+3) C := by
  unfold Binary.fieldCost area
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset k)
    (f := fun p => Binary.gap C p.1 p.2) (fun p _ _ => abs_nonneg _))
  rw [areaImage k (Binary.gap C)]
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have a := Nat.le_of_lt_succ (mem_range.mp hi)
  have b := Nat.le_of_lt_succ (mem_range.mp hj)
  have r := propagate hw hg i j a b
  have p (x y : Bool) := (site hw hg i j a b x y).1
  unfold D A B four at r
  unfold four
  linarith only [r,p false false,p false true,p true false,p true true]

end R4.Odd
