module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import VcAdler2Aeneas.Spec

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

theorem worstMono : Monotone worstCaseBVec := by
  intro i j h
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))))

theorem sharp : Stmt4_Nmax5552Sharp := by
  exact ⟨fun _ h => le_trans (worstMono h) (by decide : worstCaseBVec 5552 ≤ 4294967295),
    fun _ h => lt_of_lt_of_le (by decide : 4294967295 < worstCaseBVec 5553) (worstMono h)⟩

theorem margin : 4294967295 - worstCaseBVec 5552 = 277095 ∧
    worstCaseBVec 5553 = 4296171735 := by decide

theorem worstSucc (n : Nat) :
    worstCaseBVec n + (65520 + 255 * (n+1)) = worstCaseBVec (n+1) := by
  unfold worstCaseBVec
  rw [show (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) by ring]
  omega

structure Four where
  x : Nat
  y : Nat
  z : Nat
  w : Nat

def Four.plus (p q : Four) : Four := ⟨p.x+q.x, p.y+q.y, p.z+q.z, p.w+q.w⟩
def Four.red (p : Four) : Four := ⟨p.x%65521,p.y%65521,p.z%65521,p.w%65521⟩
def Four.sum (p : Four) := p.x+p.y+p.z+p.w
def Four.weight (p : Four) := p.y + p.z*2 + p.w*3
def Four.bounded (p : Four) (n : Nat) := p.x ≤ n ∧ p.y ≤ n ∧ p.z ≤ n ∧ p.w ≤ n
def zero4 : Four := ⟨0,0,0,0⟩
def quad (x y z w : Std.U8) : Four := ⟨x.val,y.val,z.val,w.val⟩

theorem Four.plus_bound {p q : Four} {m n : Nat} (h : p.bounded m) (g : q.bounded n) :
    (p.plus q).bounded (m+n) :=
  ⟨Nat.add_le_add h.1 g.1, Nat.add_le_add h.2.1 g.2.1,
    Nat.add_le_add h.2.2.1 g.2.2.1, Nat.add_le_add h.2.2.2 g.2.2.2⟩

theorem Four.red_bound (p : Four) : p.red.bounded 65520 := by
  unfold bounded red
  dsimp
  omega

abbrev R := ZMod 65521
theorem castRed (n : Nat) : ((n % 65521 : Nat) : R) = (n : R) := by
  exact ZMod.natCast_mod n 65521

/-- The first coordinate counts every byte once. Each B lane counts four byte positions
per quad, so the second coordinate subtracts the lane index times its A lane.
We carry this relation modulo 65521 even while machine additions are unreduced. -/
def View (a b : Nat) (p q : Four) (s : Nat × Nat) : Prop :=
  (s.1 : R) = (a : R) + p.sum ∧ (s.2 : R) = (b : R) + 4 * q.sum - p.weight

theorem view_red {a b : Nat} {p q : Four} {s : Nat × Nat} (h : View a b p q s) :
    View a (b%65521) p.red q.red s := by
  simpa only [View, Four.red, Four.sum, Four.weight, Nat.cast_add, Nat.cast_mul, castRed] using h

theorem view_quad {a b : Nat} {p q : Four} {s : Nat × Nat} (h : View a b p q s)
    (x y z w : Std.U8) :
    View a (b + 4*a) (p.plus (quad x y z w)) (q.plus (p.plus (quad x y z w)))
      ([x,y,z,w].foldl rfc1950Step s) := by
  simp only [View, Four.sum, Four.weight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  simp only [View, List.foldl_cons, List.foldl_nil, rfc1950Step, ADLER_MOD, Four.sum,
    Four.weight, Four.plus, quad, castRed, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> rw [h.1] 
  · ring
  · rw [h.2]
    ring

def Four.correct (p q : Four) : Four :=
  ⟨q.x*4,q.y*4+(65521-p.y),q.z*4+(65521-p.z)*2,q.w*4+(65521-p.w)*3⟩

theorem castSub (n : Nat) (h : n ≤ 65520) : ((65521-n : Nat) : R) = -(n : R) := by
  rw [Nat.cast_sub (by omega : n ≤ 65521), show ((65521 : Nat) : R) = 0 from
    ZMod.natCast_self 65521, zero_sub]

theorem view_finish {a b : Nat} {p q : Four} {s : Nat × Nat} (h : View a b p q s)
    (hp : p.bounded 65520) :
    View (a+p.sum) (b+(p.correct q).sum) zero4 zero4 s := by
  rcases hp with ⟨_, hy, hz, hw⟩
  simp only [View, Four.correct, Four.sum, Four.weight, zero4, Nat.cast_add, Nat.cast_mul,
    castSub _ hy, castSub _ hz, castSub _ hw, Nat.cast_ofNat, Nat.cast_zero]
  rw [h.1,h.2]
  simp only [Four.sum, Four.weight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> ring

def Normal (s : Nat × Nat) := s.1 < 65521 ∧ s.2 < 65521

theorem fold_normal (xs : List Std.U8) (s : Nat × Nat) (h : Normal s) :
    Normal (xs.foldl rfc1950Step s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    exact ⟨Nat.mod_lt _ (by decide : 0 < 65521),Nat.mod_lt _ (by decide : 0 < 65521)⟩

theorem finish {a b : Nat} {s : Nat × Nat} (h : View a b zero4 zero4 s) (hs : Normal s) :
    a % 65521 = s.1 ∧ b % 65521 = s.2 := by
  simp [View,zero4,Four.sum,Four.weight] at h
  have ha := congrArg ZMod.val h.1
  have hb := congrArg ZMod.val h.2
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt hs.2] at ha hb
  exact ⟨ha.symm,hb.symm⟩
end VcAdler2Aeneas
