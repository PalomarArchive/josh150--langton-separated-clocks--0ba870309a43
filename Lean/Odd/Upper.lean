module

public import Area

@[expose] public section
noncomputable section
namespace R4.Odd
open Finset
variable {w : Word 2}

-- Indices now measure the actual distance from the central axis.
def Z : ℕ → ℕ → ℝ
  | 0,0 => -1/2
  | 0,j+1 => -X 0 j
  | i+1,0 => X 0 i - 1
  | i+1,j+1 => X i j

def width (i j : ℕ) := 2*(1+Z i j + Z j i)
theorem swap (i j : ℕ) : width i j = width j i := by unfold width; ring
@[simp] theorem seam (j : ℕ) : width 0 j = 0 := by
  cases j <;> simp only [width,Z] <;> ring
theorem advance (i j : ℕ) : Z (i+1) j = width i j - Z i j := by
  cases i with
  | zero => cases j <;> rw [seam] <;> simp [Z,zeroX]; norm_num
  | succ i =>
    cases j with
    | zero =>
      rw [swap,seam,Z,Z,zeroX,zeroX]
      split_ifs <;> first | norm_num1; done | omega
    | succ j => simp only [width,Z,east]; ring

theorem positiveX (i j : ℕ) : 1/2 ≤ X i j := by
  cases i with
  | zero => rw [zeroX]; split <;> norm_num
  | succ i => rw [east]; linarith only [positiveX i j, positiveX j i]
termination_by i+j

theorem widthPos (i j : ℕ) : 0 ≤ width i j := by
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => rw [swap,seam]
    | succ j => simp only [width,Z]; linarith [positiveX i j, positiveX j i]

def rad (k : ℕ) (x : ℤ) := (x - ((k:ℤ)+1)).natAbs
def sign (k : ℕ) (x : ℤ) := decide ((k:ℤ)+1 < x)
def ray (k : ℕ) (x : ℤ) (j : ℕ) (h : Bool) :=
  Z (rad k x) j - if h = sign k x then 0 else width (rad k x) j

theorem move (k : ℕ) (x : ℤ) (j : ℕ) (g : Bool) :
    ray k (x+step g) j g =
    (if g = sign k x then width (rad k x) j else 0) - Z (rad k x) j := by
  unfold ray
  by_cases a : g = sign k x
  · have b : g = sign k (x + step g) := by
      cases g <;> simp [sign,step] at * <;> omega
    have c : rad k (x+step g) = rad k x + 1 := by
      cases g <;> simp [sign,step,rad] at * <;> omega
    rw [ite_eq_left b,ite_eq_left a,c,advance,sub_zero]
  rw [ite_eq_right a]
  by_cases b : rad k x = 0
  · have c : rad k (x+step g) = 1 := by
      cases g <;> simp [step,rad] at * <;> omega
    have d : g = sign k (x + step g) := by
      cases g <;> simp [sign,step,rad] at * <;> omega
    rw [ite_eq_left d,c,b,advance 0,seam,sub_zero]
  have c : rad k x = rad k (x+step g) + 1 := by
    cases g <;> simp [sign,step,rad] at * <;> omega
  have d : g ≠ sign k (x+step g) ∨ rad k (x+step g) = 0 := by
    cases g <;> simp [sign,step,rad] at * <;> omega
  rw [c,advance]
  rcases d with d|d
  · rw [ite_eq_right d]; ring
  · rw [d,seam]; split <;> ring

def tick (w : Word 2) (v : Bool) (k : ℕ) : Clock 2 where
  J x y h := if vert v x y then ray k y (rad k x) h else ray k x (rad k y) h
  φ x y i := width (rad k x) (rad k y) *
    Sharp.tab w (thru (vert v x y) (sign k x) (sign k y)) i

theorem gains (hw : w 0 ≠ w 1) (v : Bool) (k n : ℕ) : Valid w v n (tick w v k) := by
  rw [valid_iff]
  intro x y _ h i
  dsimp only [tick]
  intro _
  rw [← mul_sub,Sharp.tab_step (Binary.mixed hw),Binary.half hw]
  have hp := widthPos (rad k x) (rad k y)
  have eq : width (rad k x) (rad k y) = 2*(1+Z (rad k x) (rad k y)+Z (rad k y) (rad k x)) := rfl
  cases ha : vert v x y
  · simp only [Bool.false_eq_true,ite_false,Sharp.flipY,ha,Bool.not_false,ite_true,move]
    rw [swap (rad k y) (rad k x)]
    unfold ray
    have e := Sharp.payment false (sign k y) (sign k x) h (w i) _ hp
    have hl : thru false (sign k x) (sign k y) = thru false (sign k y) (sign k x) := by
      cases sign k x <;> cases sign k y <;> rfl
    rw [← hl] at e
    dsimp only at e
    linarith only [e,eq]
  · simp only [ite_true,Sharp.flipX,ha,Bool.not_true,Bool.false_eq_true,ite_false,move]
    unfold ray
    rw [swap (rad k y) (rad k x)]
    have e := Sharp.payment true (sign k x) (sign k y) h (w i) _ hp
    dsimp only at e
    linarith only [e,eq]

theorem incX (i j : ℕ) : X i j + 3 ≤ X (i+1) j := by
  rw [east]; linarith only [positiveX j i]

-- One step in the second coordinate can lose 1 on the seam only.
theorem incY (i j : ℕ) : X i j - 1 ≤ X i (j+1) := by
  induction i with
  | zero => rw [zeroX,zeroX]; split_ifs <;> norm_num
  | succ i ih => rw [east,east]; linarith only [ih,incX j i]

theorem monoY (i j : ℕ) : X (i+1) j ≤ X (i+1) (j+1) := by
  rw [east,east]; linarith only [incY i j,incX j i]

theorem major (i j k : ℕ) (a : i ≤ k) (b : j ≤ k) : X i j ≤ X k k := by
  have h : Monotone (fun r => X r j) := monotone_nat_of_le_succ fun r => by
    linarith only [incX r j]
  refine (h a).trans ?_
  cases k with
  | zero => have : j = 0 := by omega
            simp [this]
  | succ k => exact (monotone_nat_of_le_succ (monoY k)) b

theorem diag (k : ℕ) : 3/2 ≤ X k k := by
  have e := major 0 0 k (by omega) (by omega)
  simpa [zeroX] using e

theorem zBound (i j k : ℕ) (a : i ≤ k+1) (b : j ≤ k+1) :
    -3/2 ≤ Z i j ∧ Z i j ≤ X k k := by
  have e := diag k
  cases i with
  | zero =>
    cases j with
    | zero => rw [Z]; constructor <;> linarith
    | succ j => rw [Z,zeroX]; split <;> constructor <;> linarith
  | succ i =>
    cases j with
    | zero => rw [Z,zeroX]; split <;> constructor <;> linarith
    | succ j =>
      rw [Z]
      exact ⟨by linarith only [positiveX i j], major i j k (by omega) (by omega)⟩

theorem headBound (w : Word 2) (v : Bool) (k : ℕ) :
    HeadBound (2*k+3) (tick w v k) (headCost k) := by
  have r (x : ℤ) (j : ℕ) (h : Bool) (a : rad k x ≤ k+1) (b : j ≤ k+1) :
      -(2+3*X k k) ≤ ray k x j h ∧ ray k x j h ≤ X k k := by
    obtain ⟨p,q⟩ := zBound _ _ _ a b
    obtain ⟨s,t⟩ := zBound _ _ _ b a
    have pos := widthPos (rad k x) j
    unfold width at pos; unfold ray width
    split <;> constructor <;> linarith [diag k]
  have bound (x y : ℤ) (hi : Inside (2*k+3) x y) (h : Bool) :
      -(2+3*X k k) ≤ (tick w v k).J x y h ∧ (tick w v k).J x y h ≤ X k k := by
    unfold Inside at hi
    simp only [tick]
    split <;> apply r <;> unfold rad <;> omega
  intro x y hi h u t hu g
  unfold headCost L
  linarith only [(bound x y hi h).2,(bound u t hu g).1]

theorem exactGap (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) (x y : ℤ) :
    Binary.gap (tick w v k) x y = width (rad k x) (rad k y) / 2 := by
  simp only [Binary.gap,tick]
  rw [abs_sub_comm,← mul_sub,← Binary.rot0,Sharp.tab_step (Binary.mixed hw),
    Binary.half hw,abs_mul,abs_of_nonneg (widthPos _ _)]
  split <;> norm_num <;> ring

theorem field (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    Binary.fieldCost (2*k+3) (tick w v k) = area k := by
  have h (x y : ℤ) (e : x = (k:ℤ)+1 ∨ y = (k:ℤ)+1) :
      Binary.gap (tick w v k) x y = 0 := by
    rw [exactGap hw]
    rcases e with rfl|rfl
    · simp [rad]
    · rw [swap]; simp [rad]
  have r (i : ℕ) (s : Bool) : rad k (coord k i s) = i+1 := by
    cases s <;> simp [rad,coord] <;> omega
  rw [Binary.fieldCost,areaSum k _ h,area]
  simp only [four,exactGap hw,r,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [width,Z,L]
  ring

theorem upper (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    ∃ C : Clock 2, Valid w v (2*k+3) C ∧ HeadBound (2*k+3) C (headCost k) ∧
      Binary.fieldCost (2*k+3) C = area k :=
  ⟨tick w v k,gains hw v k _,headBound w v k,field hw v k⟩

end R4.Odd
