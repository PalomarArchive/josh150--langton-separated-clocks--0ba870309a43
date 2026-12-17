module

public import Rigidity

@[expose] public section

/- Dependent product version of the LocalDrops descent. Each step uses
   Rigidity.lower directly on a normalized slice of the original field. -/
noncomputable section
namespace Heterogeneous
open Finset Function Rigidity
variable {Q A : Type} {B : A → Type} [Fintype A] [DecidableEq A]
  [∀ z, Fintype (B z)] [∀ z, Nonempty (B z)]

abbrev Mem (B : A → Type) := (z : A) → B z
variable (rule : Q → (z : A) → B z → Q → B z → Prop) (J : Q → ℝ)

def valid (F : Mem B → ℝ) :=
  ∀ q z i r j, rule q z i r j → ∀ p : Mem B,
    J q + F (update p z i) + 1 ≤ J r + F (update p z j)

def arcs (z : A) : Graph (B z) := fun i j c =>
  ∃ q r, rule q z i r j ∧ c = 1 + J q - J r

def score (p : Mem B) := ∑ z, low (arcs rule J z) (p z)
def budget := ∑ z, D (arcs rule J z)

variable {rule J} {F : Mem B → ℝ}
omit [Fintype A] [∀ z, Fintype (B z)] [∀ z, Nonempty (B z)] in
theorem slice (h : valid rule J F) (z : A) (p : Mem B) :
    ok (arcs rule J z) (fun i => F (update p z i)) := by
  rintro i j c ⟨q,r,e,rfl⟩
  linarith [h q z i r j e p]

omit [Fintype A] in
theorem descend (h : valid rule J F) (s : Finset A) (p : Mem B) :
    ∃ y, F y + ∑ z ∈ s, low (arcs rule J z) (p z) ≤ F p := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p,by simp⟩
  | @insert z s hz ih =>
    obtain ⟨b,_,hb⟩ := exists_min_image univ (fun i => F (update p z i)) univ_nonempty
    let t := update p z b
    have g : good (arcs rule J z) (fun i => F (update p z i) - F t) := by
      refine ⟨?_,fun i => sub_nonneg.mpr (hb i (mem_univ _))⟩
      intro i j c e
      linarith [(slice h z p) i j c e]
    have drop := lower g (p z)
    rw [update_eq_self] at drop
    obtain ⟨y,hy⟩ := ih t
    have eq : (∑ i ∈ s, low (arcs rule J i) (t i)) =
        ∑ i ∈ s, low (arcs rule J i) (p i) := by
      apply sum_congr rfl
      intro i hi
      rw [show t i = p i from update_of_ne (show i ≠ z from fun e => hz (e ▸ hi)) _ _]
    rw [eq] at hy
    refine ⟨y,?_⟩
    rw [sum_insert hz]
    linarith

theorem attained (h : ∀ z, feasible (arcs rule J z)) :
    valid rule J (score rule J) ∧
      ∀ p q, score rule J p - score rule J q ≤ budget rule J := by
  constructor
  · intro q z i r j e p
    have u := (least (h z)).1 i j (1 + J q - J r) ⟨q,r,e,rfl⟩
    have eq : score rule J (update p z j) - score rule J (update p z i) =
        low (arcs rule J z) j - low (arcs rule J z) i := by
      unfold score
      rw [← sum_sub_distrib,sum_eq_single z]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    linarith
  · intro p q
    unfold score budget
    rw [← sum_sub_distrib]
    exact sum_le_sum fun z _ => (sub_le_self _ ((least (h z)).2 (q z))).trans (leD _ _)

theorem replace (h : valid rule J F) :
    valid rule J (score rule J) ∧ ∃ x y, ∀ p q,
      score rule J p - score rule J q ≤ F x - F y := by
  let x := fun z => peak (arcs rule J z)
  obtain ⟨y,t⟩ := descend h univ x
  obtain ⟨g,u⟩ := attained (rule := rule) (J := J) (fun z => ⟨_,slice h z x⟩)
  exact ⟨g,x,y,fun p q => (u p q).trans (le_sub_iff_add_le'.mpr t)⟩

theorem optimum (v : ℝ) :
    (∃ F, valid rule J F ∧ ∀ p q, F p - F q ≤ v) ↔
      (∀ z, feasible (arcs rule J z)) ∧ budget rule J ≤ v := by
  constructor
  · rintro ⟨F,h,b⟩
    let x := fun z => peak (arcs rule J z)
    obtain ⟨y,t⟩ := descend h univ x
    exact ⟨fun z => ⟨_,slice h z x⟩,le_trans (le_sub_iff_add_le'.mpr t) (b x y)⟩
  · rintro ⟨g,t⟩
    exact ⟨_,(attained g).1,fun p q => ((attained g).2 p q).trans t⟩

end Heterogeneous

/- Specialize the register semantics to ant moves. The pose includes the
coordinates and heading. Only the old square is read and written. -/
namespace AntRegisters
open Ant Function
abbrev Pose := ℤ × ℤ × Compass
variable {m n : ℕ}

def step (w : Fin m → Bool) (v : Bool) (n : ℕ) (q : Pose)
    (z : ↥(square n)) (i : Fin m) (r : Pose) (j : Fin m) :=
  let d := q.2.2
  let e := turn d (w i)
  let t := walk z.val.1 z.val.2 e
  q.1 = z.val.1 ∧ q.2.1 = z.val.2 ∧ allowed v z.val.1 z.val.2 d ∧
    t ∈ square n ∧ r = (t.1,t.2,e) ∧ j = successor i

theorem specialize (w : Fin m → Bool) (v : Bool) (J : Nonlinear.Head)
    (F : Nonlinear.Field m n) :
    Nonlinear.legal w v n J F ↔
      Heterogeneous.valid (B := fun _ : ↥(square n) => Fin m) (step w v n)
        (fun q => J q.1 q.2.1 q.2.2) F := by
  constructor
  · rintro h ⟨x,y,d⟩ ⟨⟨u,t⟩,hz⟩ i r j hs p
    simp only [step] at hs
    obtain ⟨rfl,rfl,hd,inside,rfl,rfl⟩ := hs
    specialize h x y hz d hd (update p ⟨(x,y),hz⟩ i)
    simp only [update_self,update_idem] at h
    exact h inside
  · intro h x y hz d hd p z e t inside
    have r := h (x,y,d) z (p z) (t.1,t.2,e) (successor (p z))
      ⟨rfl,rfl,hd,inside,rfl,rfl⟩ p
    rw [update_eq_self] at r
    exact r
end AntRegisters
