module

public import Specification
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Local lower bounds for differences of a function on a finite product.
    The construction is independent of any ant rule or geometry. -/
noncomputable section
open Finset Function

namespace LocalDrops

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]

theorem least {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ t : X, ∀ x : X, f t ≤ f x := by
  obtain ⟨t, _, ht⟩ := exists_min_image univ f univ_nonempty
  exact ⟨t, fun x => ht x (mem_univ _)⟩

def low {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) : ℝ :=
  f (Classical.choose (least f))

private theorem low_le {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (x : X) :
    low f ≤ f x := Classical.choose_spec (least f) x

private theorem at_low {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ x : X, f x = low f := ⟨_, rfl⟩

variable (F : (A → B) → ℝ)

/-- Drop to the minimum of one coordinate slice, minimized over contexts. -/
def table (z : A) (i : B) : ℝ :=
  low fun p : A → B => F (update p z i) - low (fun b => F (update p z b))

theorem nonneg (z : A) (i : B) : 0 ≤ table F z i := by
  unfold table
  obtain ⟨p, hp⟩ := at_low fun p : A → B =>
    F (update p z i) - low (fun b => F (update p z b))
  rw [← hp]
  exact sub_nonneg.mpr (low_le (fun b => F (update p z b)) i)

/-- Every single-coordinate lower bound holding in all contexts transfers. -/
theorem transfer (z : A) (i j : B) (c : ℝ)
    (h : ∀ p, c ≤ F (update p z j) - F (update p z i)) :
    c ≤ table F z j - table F z i := by
  unfold table
  obtain ⟨p, hp⟩ := at_low fun p : A → B =>
    F (update p z j) - low (fun b => F (update p z b))
  have hi := low_le (fun p : A → B =>
    F (update p z i) - low (fun b => F (update p z b))) p
  linarith only [hp, hi, h p]

/-- Change each coordinate of s once to its current minimizing value.
    The changes are comparisons of field values, not required to be legal moves. -/
theorem descend (s : Finset A) (p : A → B) :
    ∃ q, F q + ∑ z ∈ s, table F z (p z) ≤ F p := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p, by simp⟩
  | @insert z s hz ih =>
    obtain ⟨b, hb⟩ := at_low (fun t => F (update p z t))
    obtain ⟨q, hq⟩ := ih (update p z b)
    have eq : (∑ x ∈ s, table F x (update p z b x)) =
        ∑ x ∈ s, table F x (p x) := by
      apply sum_congr rfl
      intro x hx
      rw [update_of_ne (show x ≠ z from fun e => hz (e ▸ hx))]
    rw [eq] at hq
    have drop : table F z (p z) ≤ F p - F (update p z b) := by
      have h := low_le (fun r : A → B =>
        F (update r z (p z)) - low (fun t => F (update r z t))) p
      rw [update_eq_self, ← hb] at h
      exact h
    refine ⟨q, ?_⟩
    rw [sum_insert hz]
    linarith only [hq, drop]

/-- A single common shift puts the additive replacement between min F and F. -/
theorem sandwich :
    ∃ q, ∀ p : A → B, F q ≤ F q + ∑ z, table F z (p z) ∧
      F q + ∑ z, table F z (p z) ≤ F p := by
  obtain ⟨q, hq⟩ := least F
  refine ⟨q, fun p => ⟨le_add_of_nonneg_right (sum_nonneg fun z _ => nonneg F z (p z)), ?_⟩⟩
  obtain ⟨r, hr⟩ := descend F univ p
  exact (add_le_add_left (hq r) _).trans hr


/-- For binary slices the drop of the other phase is the rise of this phase. -/
theorem opposite (G : (A → Fin 2) → ℝ) (z : A) (i j : Fin 2) (h : i ≠ j) :
    table G z i = table (fun p => -G p) z j := by
  unfold table
  apply congrArg low
  funext p
  let g (t : Fin 2) := G (update p z t)
  have two (t : Fin 2) : t = i ∨ t = j := by omega
  obtain ⟨a,ha⟩ := at_low g
  obtain ⟨b,hb⟩ := at_low (fun t => -g t)
  change g i - low g = -g j - low (fun t => -g t)
  have u := low_le g i
  have v := low_le g j
  have s := low_le (fun t => -g t) i
  have t := low_le (fun t => -g t) j
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
    linarith only [ha,hb,u,v,s,t]

theorem binary_gap (G : (A → Fin 2) → ℝ) (z : A) (i : Fin 2) :
    |table G z 0 - table G z 1| ≤ table G z i + table (fun p => -G p) z i := by
  have a := nonneg G z 0
  have b := nonneg G z 1
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [← opposite G z 1 0 (by decide)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [← opposite G z 0 1 (by decide)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end LocalDrops

/-! Reference model on actual board colorings. A head table is unrestricted,
    including the values of arrivals from outside the board. -/
namespace Nonlinear
open Ant
open scoped ENNReal

abbrev Head := ℤ → ℤ → Compass → ℝ
abbrev Coloring (m n : ℕ) := ↥(square n) → Fin m
abbrev Field (m n : ℕ) := Coloring m n → ℝ

variable {m n : ℕ} {v : Bool} {w : Fin m → Bool} {J : Head} {F : Field m n} {B : ℝ}

def legal (w : Fin m → Bool) (v : Bool) (n : ℕ) (J : Head) (F : Field m n) :=
  ∀ x y, ∀ h : (x,y) ∈ square n, ∀ d, allowed v x y d → ∀ p : Coloring m n,
    let z : ↥(square n) := ⟨(x,y), h⟩
    let e := turn d (w (p z))
    let t := walk x y e
    t ∈ square n → J x y d + F p + 1 ≤
      J t.1 t.2 e + F (update p z (successor (p z)))

def fits (v : Bool) (n : ℕ) (J : Head) (F : Field m n) (B : ℝ) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d → ∀ p,
  ∀ u t, (u,t) ∈ square n → ∀ e, allowed v u t e → ∀ q,
    J x y d + F p ≤ J u t e + F q + B

def fieldFits (F : Field m n) (B : ℝ) := ∀ p q, F p ≤ F q + B

def headFits (v : Bool) (n : ℕ) (J : Head) (H : ℝ) :=
  ∀ x y, (x,y) ∈ square n → ∀ d, allowed v x y d →
  ∀ u t, (u,t) ∈ square n → ∀ e, allowed v u t e →
    J x y d ≤ J u t e + H

def optimum (w : Fin m → Bool) (v : Bool) (n : ℕ) : ℝ≥0∞ :=
  ⨅ B : ℝ, ⨅ _ : ∃ J F, legal w v n J F ∧ fits v n J F B, ENNReal.ofReal B

/-- The forward construction leaves J unchanged, with zero padding off board. -/
def compress [NeZero m] (J : Head) (F : Field m n) : Tables m where
  head := J
  site x y i := if h : (x,y) ∈ square n then LocalDrops.table F ⟨(x,y),h⟩ i else 0

def expand (n : ℕ) (T : Tables m) : Field m n := fun p =>
  ∑ z : ↥(square n), T.site z.val.1 z.val.2 (p z)

theorem compress_legal [NeZero m] (hf : legal w v n J F) :
    Ant.legal w v n (compress J F) := by
  intro x y h d hd i e t ht
  let z : ↥(square n) := ⟨(x,y), h⟩
  have step (p : Coloring m n) :
      1 + J x y d - J t.1 t.2 e ≤
        F (update p z (successor i)) - F (update p z i) := by
    have a := hf x y h d hd (update p z i)
    change (let e' := turn d (w (update p z i z))
            let t' := walk x y e'
            t' ∈ square n → J x y d + F (update p z i) + 1 ≤
              J t'.1 t'.2 e' + F (update (update p z i) z (successor (update p z i z)))) at a
    simp only [update_self, update_idem] at a
    dsimp only [t,e]
    linarith only [a ht]
  have a := LocalDrops.transfer F z i (successor i) _ step
  simp only [compress, dite_eq_left h]
  dsimp only [z] at a
  linarith only [a]

theorem compress_bounds [NeZero m] (J : Head) (F : Field m n) :
    ∃ q, ∀ p, 0 ≤ expand n (compress J F) p ∧
      F q + expand n (compress J F) p ≤ F p := by
  obtain ⟨q, hq⟩ := LocalDrops.sandwich F
  refine ⟨q, fun p => ?_⟩
  have eq : expand n (compress J F) p = ∑ z, LocalDrops.table F z (p z) := by
    apply sum_congr rfl
    rintro ⟨⟨x,y⟩, h⟩ _
    simp only [compress, dite_eq_left h]
  rw [eq]
  exact ⟨by linarith only [(hq p).1], (hq p).2⟩

theorem compress_field [NeZero m] (J : Head) (hf : fieldFits F B) :
    fieldFits (expand n (compress J F)) B := by
  obtain ⟨r, h⟩ := compress_bounds J F
  intro p q
  linarith only [(h p).2,(h q).1,hf p r]

theorem compress_total [NeZero m] (hf : fits v n J F B) :
    fits v n J (expand n (compress J F)) B := by
  obtain ⟨r, h⟩ := compress_bounds J F
  intro x y hi d hd p u t hu e he q
  linarith only [(h p).2,(h q).1,hf x y hi d hd p u t hu e he r]

variable (T : Tables m)

theorem expand_legal (hT : Ant.legal w v n T) :
    legal w v n T.head (expand n T) := by
  intro x y h d hd p z e t ht
  have a := hT x y h d hd (p z) ht
  change T.head x y d + T.site x y (p z) + 1 ≤
    T.head t.1 t.2 e + T.site x y (successor (p z)) at a
  let q := update p z (successor (p z))
  let f (r : Coloring m n) (u : ↥(square n)) := T.site u.val.1 u.val.2 (r u)
  have rest : (∑ u ∈ univ.erase z, f p u) = ∑ u ∈ univ.erase z, f q u := by
    apply sum_congr rfl
    intro u hu
    simp only [q,f,update_of_ne (mem_erase.mp hu).1]
  change T.head x y d + (∑ u, f p u) + 1 ≤ T.head t.1 t.2 e + ∑ u, f q u
  rw [← add_sum_erase _ (f p) (mem_univ z), ← add_sum_erase _ (f q) (mem_univ z), rest]
  have fq : f q z = T.site x y (successor (p z)) := by simp only [f, q, update_self]; rfl
  have fp : f p z = T.site x y (p z) := rfl
  rw [fp, fq]
  linarith only [a]

def restrict (n : ℕ) (p : ℤ × ℤ → Fin m) : Coloring m n := fun z => p z.val

theorem total_eq (n : ℕ) (x y : ℤ) (d : Compass) (p : ℤ × ℤ → Fin m) :
    Ant.total T n x y d p = T.head x y d + expand n T (restrict n p) := by
  unfold Ant.total expand restrict
  rw [← sum_attach, attach_eq_univ]

theorem expand_fits [NeZero m] :
    Ant.fits T v n B ↔ fits v n T.head (expand n T) B := by
  constructor
  · intro h x y hi d hd p u t hu e he q
    let ext (r : Coloring m n) (z : ℤ × ℤ) := if hz : z ∈ square n then r ⟨z,hz⟩ else 0
    have eq (r : Coloring m n) : restrict n (ext r) = r := by
      funext z
      simp [restrict, ext, z.property]
    specialize h x y hi d hd (ext p) u t hu e he (ext q)
    rw [total_eq, total_eq, eq, eq] at h
    exact h
  · intro h x y hi d hd p u t hu e he q
    rw [total_eq,total_eq]
    exact h x y hi d hd _ u t hu e he _

/-- One and the same replacement preserves all total and field budgets and J. -/
theorem replace [NeZero m] (hf : legal w v n J F) :
    ∃ T, T.head = J ∧ Ant.legal w v n T ∧
      (∀ b, fits v n J F b → Ant.fits T v n b) ∧
      (∀ b, fieldFits F b → fieldFits (expand n T) b) := by
  exact ⟨compress J F,rfl,compress_legal hf,
    fun _ h => (expand_fits _).mpr (compress_total h),fun _ h => compress_field J h⟩

theorem budgets [NeZero m] :
    (∃ F, legal w v n J F ∧ fits v n J F B) ↔
    ∃ T, T.head = J ∧ Ant.legal w v n T ∧ Ant.fits T v n B := by
  constructor
  · rintro ⟨F,hf,hb⟩
    obtain ⟨T,rfl,ht,h,_⟩ := replace hf
    exact ⟨T,rfl,ht,h _ hb⟩
  · rintro ⟨T,rfl,ht,hb⟩
    exact ⟨expand n T,expand_legal T ht,(expand_fits T).mp hb⟩

theorem total_budgets [NeZero m] :
    (∃ J F, legal w v n J F ∧ fits v n J F B) ↔
    ∃ T, Ant.legal w v n T ∧ Ant.fits T v n B := by
  constructor
  · rintro ⟨J,h⟩
    obtain ⟨T,_,ht,hb⟩ := budgets.mp h
    exact ⟨T,ht,hb⟩
  · rintro ⟨T,ht,hb⟩
    exact ⟨T.head,budgets.mpr ⟨T,rfl,ht,hb⟩⟩

theorem same_optimum [NeZero m] (w : Fin m → Bool) (v : Bool) (n : ℕ) :
    optimum w v n = Ant.optimum w v n := by
  simp only [optimum,Ant.optimum,total_budgets]

end Nonlinear
