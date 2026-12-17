module

public import Upper
public import R4.Faces

@[expose] public section
noncomputable section
namespace R4.Prices
open Finset
def D (i j : ℕ) : ℝ := Ant.point i j
def S (i : ℕ) := D i i
theorem recD (i j : ℕ) :
    D (i+1) (j+1) = D (i+1) j + D i (j+1) + 3*D i j := by
  have h : Ant.point (i+1) (j+1) = Ant.point (i+1) j + Ant.point i (j+1) + 3*Ant.point i j := rfl
  simp [D,h]
@[simp] theorem leftD (j : ℕ) : D 0 j = 1 := by simp [D,Ant.point]
@[simp] theorem rightD (i : ℕ) : D i 0 = 1 := by cases i <;> simp [D,Ant.point]
@[simp] theorem edgeL (j : ℕ) : D 1 j = 1 + 4*j := by
  induction j with
  | zero => simp
  | succ j ih => rw [recD 0,ih,leftD,leftD,Nat.cast_succ]; ring
@[simp] theorem edgeR (i : ℕ) : D i 1 = 1 + 4*i := by
  induction i with
  | zero => simp
  | succ i ih => rw [recD i 0,ih,rightD,rightD,Nat.cast_succ]; ring

def A (x : ℕ → ℕ → ℝ) (i j : ℕ) := 2+x i j+x j i
theorem extend (x d : ℕ → ℕ → ℝ)
    (adv : ∀ i j, x (i+1) j = 2 + x i j + 2*x j i)
    (rec' : ∀ i j, d (i+1) (j+1) = d (i+1) j + d i (j+1) + 3*d i j)
    (a : ∀ i, A x i 0 = d i 0) (b : ∀ j, A x 0 j = d 0 j) (i j : ℕ) :
    A x i j = d i j := by
  induction i generalizing j with
  | zero => apply b
  | succ i ih =>
    induction j with
    | zero => apply a
    | succ j hj =>
      rw [rec',← hj,← ih,← ih]
      unfold A
      simp only [adv]; ring

theorem oddD (i j : ℕ) : Odd.L i j = D (i+1) (j+1) - 1 := by
  have e (a b : ℕ) : Odd.Z (a+1) b = 2 + Odd.Z a b + 2*Odd.Z b a := by
    rw [Odd.advance,Odd.width]; ring
  have h := extend Odd.Z D e recD
    (by intro a; have t := Odd.seam a; unfold Odd.width at t; rw [rightD,A]; linarith)
    (by intro a; have t := Odd.seam a; unfold Odd.width at t; rw [leftD,A]; linarith)
    (i+1) (j+1)
  rw [← h,A,Odd.Z,Odd.Z,Odd.L]; ring

variable {w : Word 2}
theorem evenD (hw : w 0 ≠ w 1) (v : Bool) (i j : ℕ) :
    Binary.L w v i j = (D (i+1) (j+1) - D i j)/2 - 1 := by
  have z (a : ℕ) : Sharp.X w v 0 a = 0 := by rw [Sharp.X]
  have t (a : ℕ) : Sharp.X w v a 0 = 2*a := by
    induction a with
    | zero => simp [z]
    | succ a ih => rw [Binary.east2 hw,z,ih,Nat.cast_succ]; ring
  have h := extend (Sharp.X w v) (fun a b => (D (a+1) (b+1) - D a b)/2)
    (Binary.east2 hw v)
    (by intro a b; linarith only [recD (a+1) (b+1),recD a b])
    (by intro a; simp [A,z,t]; ring)
    (by intro a; simp [A,z,t]; ring) i j
  change A _ _ _ = _ at h
  unfold Binary.L A at *
  linarith only [h]

def block (a n : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n, D (i+a) (j+a)

theorem telescoping (a n : ℕ) :
    4*block a n = D (n+a) (n+a) - D a (n+a) - (D (n+a) a - D a a) := by
  have row (i : ℕ) : 4 * ∑ j ∈ range n, D i (j+a) =
      (D (i+1) (n+a) - D i (n+a)) - (D (i+1) a - D i a) := by
    rw [mul_sum]
    have h := sum_range_sub (fun j => D (i+1) (j+a) - D i (j+a)) n
    simp only [zero_add] at h
    rw [← h]
    apply sum_congr rfl
    intro j _
    rw [Nat.succ_add,recD]; ring
  unfold block
  rw [mul_sum]
  simp_rw [row]
  rw [sum_sub_distrib]
  have h (b : ℕ) : ∑ i ∈ range n, (D (i+a+1) b - D (i+a) b) = D (n+a) b - D a b := by
    simpa only [Nat.succ_add,zero_add] using sum_range_sub (fun i => D (i+a) b) n
  rw [h,h]

theorem oddPrices (k : ℕ) :
    Odd.headCost k = 2*(S (k+1)-1) ∧
    Odd.area k = S (k+2) - 1 - 4*((k:ℝ)+2)^2 := by
  constructor
  · rw [Odd.headCost,oddD,S]
  · have h := telescoping 1 (k+1)
    rw [edgeL,edgeR,edgeL] at h
    simp only [Odd.area,oddD,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      mul_one,S,Nat.cast_succ]
    unfold block at h
    push_cast at h
    linarith only [h]

theorem evenPrices (k : ℕ) :
    (Ant.exactHead k : ℝ) = S (k+1) - S k - 2 ∧
    (Ant.exactPrice k : ℝ) - Ant.exactHead k =
      (S (k+2) - S (k+1))/2 - 1 - (2*(k:ℝ)+3)^2 := by
  let w : Word 2 := fun i => decide (i = 0)
  have hw : w 0 ≠ w 1 := by decide
  rw [← Binary.headFormula hw true,← Binary.formula hw true,Binary.cost,add_sub_cancel_left]
  constructor
  · rw [evenD hw,S,S]; ring
  · have h := telescoping 1 (k+1)
    have g := telescoping 0 (k+1)
    rw [edgeL,edgeR,edgeL] at h
    simp only [block,Nat.add_zero,leftD,rightD] at g
    simp only [evenD hw,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      mul_one,S,Nat.cast_succ,div_eq_mul_inv,← sum_mul]
    unfold block at h
    push_cast at h
    linarith only [h,g]
end R4.Prices
