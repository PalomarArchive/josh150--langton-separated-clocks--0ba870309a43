module

public import Specification
public import R4

@[expose] public section
noncomputable section
namespace Ant
open R4 Compass
variable {m n : ℕ} {v : Bool} {w : Word m} {B : ℝ}

def decode (a h : Bool) : Compass :=
  if a then (if h then north else south) else (if h then east else west)
def sign : Compass → Bool
  | north | east => true
  | _ => false

theorem toAxis (a h : Bool) : axis (decode a h) = a := by cases a <;> cases h <;> rfl
theorem toSign (a h : Bool) : sign (decode a h) = h := by cases a <;> cases h <;> rfl
theorem back {x y : ℤ} {d : Compass} (ha : allowed v x y d) :
    decode (vert v x y) (sign d) = d := by
  change axis d = vert v x y at ha
  rw [← ha]; cases d <;> rfl

theorem member {x y : ℤ} : (x,y) ∈ square n ↔ Inside n x y := by
  simp [Inside,square,and_assoc]

theorem phase (i : Fin m) : successor i = finRotate m i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨i,hi⟩ := i
    by_cases h : i < k
    · rw [finRotate_of_lt h]; simp [successor, h]
    · have he : i = k := by omega
      subst i
      rw [finRotate_last']; simp [successor]

def project (v : Bool) (T : Tables m) : Clock m :=
  ⟨fun x y h => T.head x y (decode (vert v x y) h), T.site⟩

def liftClock (C : Clock m) : Tables m :=
  ⟨fun x y d => C.J x y (sign d), C.φ⟩

theorem project_lift (v : Bool) (C : Clock m) : project v (liftClock C) = C := by
  simp [project,liftClock,toSign]

theorem move_eq (x y : ℤ) (h l v : Bool) :
    let a := vert v x y
    let g := if l = a then h else !h
    let u := if a then x + step g else x
    let t := if a then y else y + step g
    let e := turn (decode a h) l
    walk x y e = (u,t) ∧ decode (vert v u t) g = e := by
  cases v <;> cases h <;> cases l <;> simp [vert] <;> split_ifs <;>
    simp_all [turn,decode,step,walk,sub_eq_add_neg] <;> omega

theorem legal_iff (T : Tables m) : legal w v n T ↔ Valid w v n (project v T) := by
  rw [valid_iff]
  have eqv (x y : ℤ) (h : Bool) (i : Fin m) :
      let a := vert v x y
      let g := if w i = a then h else !h
      let u := if a then x + step g else x
      let t := if a then y else y + step g
      let d := decode a h
      let e := turn d (w i)
      let z := walk x y e
      (z ∈ square n → T.head x y d + T.site x y i + 1 ≤
        T.head z.1 z.2 e + T.site x y (successor i)) ↔
      (Inside n u t → 1 ≤ T.site x y (finRotate m i) - T.site x y i +
        ((project v T).J u t g - (project v T).J x y h)) := by
    have hm := move_eq x y h (w i) v
    dsimp only [project] at hm ⊢
    rw [hm.1, member, hm.2, phase]
    dsimp only
    constructor <;> intro f hi <;> linarith [f hi]
  constructor
  · intro hl x y hi h i
    exact (eqv x y h i).mp (hl x y (member.mpr hi) _ (toAxis _ h) i)
  · intro hg x y hi d hd i
    rw [← back hd]
    exact (eqv x y (sign d) i).mpr (hg x y (member.mp hi) (sign d) i)

theorem fits_iff (T : Tables m) : fits T v n B ↔ RangeBound n (project v T) B := by
  constructor
  · intro hf x y hi h p u t hu g q
    rw [sub_le_iff_le_add']
    exact hf x y (member.mpr hi) _ (toAxis _ h) p u t (member.mpr hu) _ (toAxis _ g) q
  · intro hr x y hi d hd p u t hu e he q
    rw [← back hd, ← back he]
    exact sub_le_iff_le_add'.mp (hr x y (member.mp hi) (sign d) p u t (member.mp hu) (sign e) q)

theorem same_optimum (w : Word m) (v : Bool) (n : ℕ) : optimum w v n = M w v n := by
  unfold optimum M
  apply le_antisymm
  · refine le_iInf fun C => le_iInf fun hc => le_iInf fun b => le_iInf fun hb => ?_
    refine iInf_le_of_le b (iInf_le_of_le ⟨liftClock C, ?_, ?_⟩ le_rfl)
    · rw [legal_iff,project_lift]; exact hc
    · rw [fits_iff,project_lift]; exact hb
  · refine le_iInf fun b => le_iInf fun ⟨T,ht,hb⟩ => ?_
    exact iInf_le_of_le (project v T) (iInf_le_of_le ((legal_iff T).mp ht)
      (iInf_le_of_le b (iInf_le_of_le ((fits_iff T).mp hb) le_rfl)))

theorem freq_eq (w : Word m) (l : Bool) : fraction w l = freq w l := by
  simp [fraction,freq]
end Ant
