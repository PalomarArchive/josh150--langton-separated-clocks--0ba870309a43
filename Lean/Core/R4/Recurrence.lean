module

public import R4.Fold

@[expose] public section
noncomputable section
namespace R4
variable {m k : ℕ} {w : Word m} {vp : Bool} {R : ℝ}

namespace Grid
variable (G : Grid w vp k R)

def D (i j : ℕ) := (1 + G.X i j + G.Y i j) / freq w (alt vp (i+j))

theorem scale (hw : Mixed w) (i j : ℕ) :
    freq w (alt vp (i+j)) * G.D i j = 1 + G.X i j + G.Y i j :=
  mul_div_cancel₀ _ (hw.pos _).ne'

theorem edge (hw : Mixed w) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    G.D i j ≤ G.X (i+1) j + G.X i j ∧ G.D i j ≤ G.Y i (j+1) + G.Y i j := by
  unfold D
  constructor <;> rw [div_le_iff₀ (hw.pos _),mul_comm]
  · exact G.east i j hi hj
  · exact G.north i j hi hj

theorem stepPos (hw : Mixed w) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k)
    (hx : 0 ≤ G.X i j) (hy : 0 ≤ G.Y i j) :
    0 ≤ G.X (i+1) j ∧ 0 ≤ G.Y i (j+1) ∧ 1 ≤ G.D i j := by
  have hc : freq w (alt vp (i+j)) ≤ 1 :=
    by linarith [hw.add (alt vp (i+j)), hw.pos (!(alt vp (i+j)))]
  have hd : 1 + G.X i j + G.Y i j ≤ G.D i j := by
    unfold D
    apply le_div_iff₀ (hw.pos _) |>.mpr
    exact mul_le_of_le_one_right (by linarith) hc
  have h := G.edge hw i j hi hj
  exact ⟨by linarith, by linarith, by linarith⟩

theorem nonneg (hw : Mixed w) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    0 ≤ G.X i j ∧ 0 ≤ G.Y i j := by
  constructor
  · cases i with
    | zero => rw [G.left]
    | succ i =>
      have h := nonneg hw i j (by omega) hj
      exact (G.stepPos hw i j (by omega) hj h.1 h.2).1
  · cases j with
    | zero => rw [G.bottom]
    | succ j =>
      have h := nonneg hw i j hi (by omega)
      exact (G.stepPos hw i j hi (by omega) h.1 h.2).2.1
termination_by i+j

theorem one (hw : Mixed w) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) : 1 ≤ G.D i j := by
  have h := G.nonneg hw i j hi hj
  exact (G.stepPos hw i j hi hj h.1 h.2).2.2

theorem recurrence (hw : Mixed w) (i j : ℕ) (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    let c := freq w (alt vp (i+j))
    c * (G.D i (j+1) + G.D (i+1) j) + (2-c)*G.D i j ≤
      c * G.D (i+1) (j+1) := by
  have h₀ := G.edge hw i j (by omega) (by omega)
  have h₁ := (G.edge hw i (j+1) (by omega) hj).1
  have h₂ := (G.edge hw (i+1) j hi (by omega)).2
  have a := G.scale hw i j
  have b := G.scale hw i (j+1)
  have d := G.scale hw (i+1) j
  have e := G.scale hw (i+1) (j+1)
  have hf : freq w (!(alt vp (i+j))) = 1 - freq w (alt vp (i+j)) :=
    by linarith [hw.add (alt vp (i+j))]
  rw [← Nat.add_assoc, toggle, hf] at b
  rw [Nat.succ_add, toggle, hf] at d
  rw [Nat.succ_add, ← Nat.add_assoc i j 1, toggle, toggle, Bool.not_not] at e
  dsimp only
  linarith only [h₀.1,h₀.2,h₁,h₂,a,b,d,e]
end Grid
end R4
