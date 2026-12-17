module

public import R4.Attain

@[expose] public section
noncomputable section
namespace R4.Binary
open Sharp Finset

-- Invert the triangular face recurrence. This operator commutes with
-- reflection weights and inclusive sums in either coordinate.
abbrev Plane := ℕ → ℕ → ℝ

def source (f : Plane) : Plane
  | 0, 0 => f 0 0
  | i+1, 0 => f (i+1) 0 - f i 0
  | 0, j+1 => f 0 (j+1) - f 0 j
  | i+1, j+1 => f (i+1) (j+1) - f (i+1) j - f i (j+1) - 3 * f i j

theorem unique {f g : Plane} (h : source f = source g) (i j : ℕ) : f i j = g i j := by
  have e := congrFun (congrFun h i) j
  cases i <;> cases j <;> rw [source,source] at e
  · exact e
  · rename_i j; linarith only [e,unique h 0 j]
  · rename_i i; linarith only [e,unique h i 0]
  · rename_i i j; linarith only [e,unique h i j,unique h (i+1) j,unique h i (j+1)]
termination_by i+j

def pre (f : Plane) (i j : ℕ) := ∑ a ∈ range (i+1), f a j
def tr (f : Plane) (i j : ℕ) := f j i
def mix (a : ℝ) (f : Plane) (b : ℝ) (g : Plane) : Plane := fun i j => a*f i j + b*g i j

theorem srcTr (f : Plane) : source (tr f) = tr (source f) := by
  funext i j
  cases i <;> cases j <;> simp [tr,source]; ring

theorem srcMix (a b : ℝ) (f g : Plane) :
    source (mix a f b g) = mix a (source f) b (source g) := by
  funext i j
  cases i <;> cases j <;> simp [mix,source] <;> ring

theorem srcPre (f : Plane) : source (pre f) = pre (source f) := by
  funext i j
  induction i with
  | zero => cases j <;> simp [source,pre]
  | succ i ih =>
    have h : pre (source f) (i+1) j = pre (source f) i j + source f (i+1) j := by
      unfold pre; rw [sum_range_succ]
    rw [h,← ih]
    cases i <;> cases j <;> simp [source,pre,sum_range_succ] <;> ring

def foldOne (f : Plane) := mix 2 (pre f) (-1) f
def reflect (f : Plane) := foldOne (tr (foldOne (tr f)))
def charge (f : Plane) := mix 1 f 2 (pre (tr (pre (tr f))))

theorem srcReflect (f : Plane) : source (reflect f) = reflect (source f) := by
  simp only [reflect,foldOne,srcMix,srcTr,srcPre]
theorem srcCharge (f : Plane) : source (charge f) = charge (source f) := by
  simp only [charge,srcMix,srcTr,srcPre]

def weight (i : ℕ) : ℝ := if i = 0 then 1 else 2
def delta (i : ℕ) : ℝ := if i = 0 then 1 else 0
def F : Plane := fun i j => Ant.faces i j

theorem srcF : source F = fun i j => 2 + delta i * delta j := by
  have x (i : ℕ) : Ant.faces (i+1) 0 = Ant.faces i 0 + 2 := rfl
  have y (j : ℕ) : Ant.faces 0 j = 3 + 2*j := rfl
  have z (i j : ℕ) : Ant.faces (i+1) (j+1) =
      Ant.faces (i+1) j + Ant.faces i (j+1) + 3 * Ant.faces i j + 2 := rfl
  funext i j
  cases i <;> cases j <;> simp [source,F,x,y,z,delta] <;> ring

theorem srcL {w : Word 2} (hw : w 0 ≠ w 1) (v : Bool) :
    source (L w v) = fun i j => weight i * weight j := by
  funext i j
  cases i <;> cases j <;> simp only [source,L,east2 hw,weight,Nat.succ_ne_zero,ite_true,
    ite_false,show ∀ a, X w v 0 a = 0 from fun a => by rw [X]] <;> ring

theorem sumW (i : ℕ) : ∑ a ∈ range (i+1), weight a = 2*i+1 := by
  rw [sum_range_succ']
  simp [weight,mul_comm]

theorem sumD (i : ℕ) : ∑ a ∈ range (i+1), delta a = 1 := by
  simp [delta]

theorem identity {w : Word 2} (hw : w 0 ≠ w 1) (v : Bool) :
    reflect F = charge (L w v) := by
  suffices source (reflect F) = source (charge (L w v)) from funext fun i =>
    funext fun j => unique this i j
  rw [srcReflect,srcCharge,srcF,srcL hw]
  funext i j
  simp only [reflect,charge,foldOne,mix,tr,pre,sum_add_distrib,← mul_sum,← sum_mul,
    sumW,sumD,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have e (a : ℕ) : weight a = 2 - delta a := by unfold weight delta; split <;> norm_num
  rw [e i,e j]
  ring

theorem foldEval (f : Plane) (i j : ℕ) :
    foldOne f i j = f i j + 2 * ∑ a ∈ range i, f a j := by
  unfold foldOne mix pre; rw [sum_range_succ]; ring

theorem formula {w : Word 2} (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    cost w v k = (Ant.exactPrice k : ℝ) := by
  calc
    _ = 2 * charge (L w v) k k := by simp only [cost,charge,mix,pre,tr]; ring
    _ = 2 * reflect F k k := by rw [identity hw]
    _ = _ := by
      simp only [reflect,foldEval,tr,F,Ant.exactPrice,Ant.folded,Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_add,Nat.cast_sum]

def pointPlane : Plane := fun i j => Ant.point i j

theorem srcPoint : source pointPlane = fun i j => delta i * delta j := by
  have x (i : ℕ) : Ant.point i 0 = 1 := by cases i <;> rfl
  have y (j : ℕ) : Ant.point 0 j = 1 := rfl
  have z (i j : ℕ) : Ant.point (i+1) (j+1) =
      Ant.point (i+1) j + Ant.point i (j+1) + 3 * Ant.point i j := rfl
  funext i j
  cases i <;> cases j <;> simp [source,pointPlane,x,y,z,delta]; ring

theorem headFormula {w : Word 2} (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    2 * L w v k k = (Ant.exactHead k : ℝ) := by
  have hs : source (reflect pointPlane) = source (L w v) := by
    rw [srcReflect,srcPoint,srcL hw]
    funext i j
    simp only [reflect,foldOne,mix,tr,pre,sum_add_distrib,← mul_sum,← sum_mul,sumD]
    have e (a : ℕ) : weight a = 2 - delta a := by unfold weight delta; split <;> norm_num
    rw [e i,e j]; ring
  rw [← unique hs k k]
  simp only [reflect,foldEval,tr,pointPlane,Ant.exactHead,Ant.folded,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_add,Nat.cast_sum]
end R4.Binary
