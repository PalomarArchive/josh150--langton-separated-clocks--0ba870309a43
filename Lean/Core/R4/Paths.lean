module

public import R4.Walk

@[expose] public section
noncomputable section
namespace R4.Sharp
variable {m : ℕ} {w : Word m} {v : Bool}

def wt (w : Word m) (s : Bool) := (2-freq w s)/freq w s
theorem wt_one (hw : Mixed w) (s : Bool) : 1 ≤ wt w s := by
  rw [wt, le_div_iff₀ (hw.pos s)]
  linarith [hw.add s,hw.pos (!s)]

-- A diagonal step consumes two levels. The other steps are recorded
-- by their number h; the function f supplies their multiplicity.
def run (w : Word m) (v : Bool) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | 1, f => f 1
  | d+2, f => run w v (d+1) (fun h => f (h+1)) + wt w (alt v d) * run w v d f

theorem recurse (w : Word m) (v : Bool) (d : ℕ) (f : ℕ → ℝ) :
    run w v (d+2) f = run w v (d+1) (fun h => f (h+1)) + wt w (alt v d) * run w v d f := by rw [run]

theorem lin (w : Word m) (v : Bool) (d : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    run w v d (fun i => a*f i+b*g i) = a*run w v d f+b*run w v d g := by
  match d with
  | 0 | 1 => rfl
  | d+2 =>
    rw [run, lin w v (d+1) (fun i => f (i+1)) (fun i => g (i+1)) a b,
      lin w v d f g, recurse w v d f, recurse w v d g]
    ring

theorem scale_run (w : Word m) (v : Bool) (d : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    run w v d (fun i => a*f i) = a*run w v d f := by
  simpa using lin w v d f f a 0

theorem mono (hw : Mixed w) (v : Bool) (d : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i, i ≤ d → i%2 = d%2 → f i ≤ g i) :
    run w v d f ≤ run w v d g := by
  match d with
  | 0 => exact h 0 le_rfl rfl
  | 1 => exact h 1 le_rfl rfl
  | d+2 =>
    rw [run, recurse w v d g]
    have hp := wt_one hw (alt v d)
    apply add_le_add
    · exact mono hw v (d+1) _ _ fun i hi he => h (i+1) (by omega) (by omega)
    · exact mul_le_mul_of_nonneg_left (mono hw v d _ _ fun i hi he =>
        h i (by omega) (by omega)) (by linarith)

theorem run_zero (w : Word m) (v : Bool) (d : ℕ) (f : ℕ → ℝ) (h : ∀ i ≤ d, f i = 0) :
    run w v d f = 0 := by
  match d with
  | 0 => exact h 0 le_rfl
  | 1 => exact h 1 le_rfl
  | d+2 =>
    rw [run, run_zero w v (d+1) _ (fun i hi => h (i+1) (by omega)),
      run_zero w v d _ (fun i hi => h i (by omega)),mul_zero,add_zero]

theorem run_tip (w : Word m) (v : Bool) (d : ℕ) (f : ℕ → ℝ)
    (h : ∀ i < d, f i = 0) : run w v d f = f d := by
  match d with
  | 0 | 1 => rfl
  | d+2 =>
    rw [run,run_tip w v (d+1) _ (fun i hi => h (i+1) (by omega)),
      run_zero w v d _ (fun i hi => h i (by omega)),mul_zero,add_zero]

def G (w : Word m) (v : Bool) (i j : ℕ) :=
  run w v (i+j) (fun h => walk h ((i:ℤ)-j))

@[simp] theorem left (w : Word m) (v : Bool) (j : ℕ) : G w v 0 j = 1 := by
  simp only [G,zero_add,Nat.cast_zero,zero_sub]
  rw [run_tip _ _ _ _ (fun i hi => walk_zero i _ (by omega)),(walk_edge j).2]

@[simp] theorem bottom (w : Word m) (v : Bool) (i : ℕ) : G w v i 0 = 1 := by
  simp only [G,Nat.add_zero,Nat.cast_zero,sub_zero]
  rw [run_tip _ _ _ _ (fun j hj => walk_zero j _ (by omega)),(walk_edge i).1]

theorem green (w : Word m) (v : Bool) (i j : ℕ) :
    G w v (i+1) (j+1) = G w v i (j+1) + G w v (i+1) j + wt w (alt v (i+j))*G w v i j := by
  unfold G
  rw [show i+1+(j+1) = i+j+2 by omega, Nat.succ_add i j, ← Nat.add_assoc i j 1,
    show ((i+1:ℕ):ℤ) - ((j+1:ℕ):ℤ) = (i:ℤ)-j by omega,run]
  congr 1
  simp only [walk,show (i:ℤ)-j-1 = i-((j+1:ℕ):ℤ) by omega,
    show (i:ℤ)-j+1 = ((i+1:ℕ):ℤ)-j by omega]
  simpa only [one_mul] using lin w v (i+j+1) (fun h => walk h ((i:ℤ)-((j+1:ℕ):ℤ)))
    (fun h => walk h (((i+1:ℕ):ℤ)-j)) 1 1

theorem positive (hw : Mixed w) (v : Bool) (i j : ℕ) : 1 ≤ G w v i j := by
  match i,j with
  | 0,_ | _,0 => simp
  | i+1,j+1 =>
    rw [green]
    have h := mul_le_mul_of_nonneg_left (positive hw v i j)
      (by linarith [wt_one hw (alt v (i+j))] : 0 ≤ wt w (alt v (i+j)))
    linarith [positive hw v i (j+1),positive hw v (i+1) j,wt_one hw (alt v (i+j))]
termination_by i+j
end R4.Sharp
