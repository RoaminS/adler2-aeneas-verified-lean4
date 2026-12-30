module
public import VcAdler2Aeneas.LaneMath

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

def u (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
theorem uv {n : Nat} (h : n ≤ 4294967295) : (u n).val = n :=
  Nat.mod_eq_of_lt (by omega : n < 4294967296)

def vec (x y z w : Nat) : adler2.algo.U32X4 := Array.make 4#usize [u x,u y,u z,u w]
def enc (p : Four) := vec p.x p.y p.z p.w
theorem idx0 (x y z w : Nat) : Array.index_usize (vec x y z w) 0#usize = ok (u x) := by
  simp [Array.index_usize, vec, Array.make]
theorem upd0 (x y z w t : Nat) : Array.update (vec x y z w) 0#usize (u t) = ok (vec t y z w) := by
  simp [Array.update, vec, Array.make]
theorem idx1 (x y z w : Nat) : Array.index_usize (vec x y z w) 1#usize = ok (u y) := by
  simp [Array.index_usize, vec, Array.make]
theorem upd1 (x y z w t : Nat) : Array.update (vec x y z w) 1#usize (u t) = ok (vec x t z w) := by
  simp [Array.update, vec, Array.make]
theorem idx2 (x y z w : Nat) : Array.index_usize (vec x y z w) 2#usize = ok (u z) := by
  simp [Array.index_usize, vec, Array.make]
theorem upd2 (x y z w t : Nat) : Array.update (vec x y z w) 2#usize (u t) = ok (vec x y t w) := by
  simp [Array.update, vec, Array.make]
theorem idx3 (x y z w : Nat) : Array.index_usize (vec x y z w) 3#usize = ok (u w) := by
  simp [Array.index_usize, vec, Array.make]
theorem upd3 (x y z w t : Nat) : Array.update (vec x y z w) 3#usize (u t) = ok (vec x y z t) := by
  simp [Array.update, vec, Array.make]
theorem widen (x : Std.U8) : core.convert.num.FromU32U8.from x = u x.val := by
  apply UScalar.eq_of_val_eq
  rw [uv (by scalar_tac)]
  scalar_tac
/-- A Rust effect or divergence makes this WP false. Only a return can satisfy it. -/
theorem runWP {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ z, m = ok z ∧ P z := by
  cases m using Result.cases with
  | ret z => exact ⟨z,rfl,(WP.spec_ok z).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem addU (x y : Nat) (h : x+y ≤ 4294967295) : u x + u y = ok (u (x+y)) := by
  have g := UScalar.add_spec (x:=u x) (y:=u y) (by rw [uv (by omega),uv (by omega)]; unfold UScalar.max; exact h)
  obtain ⟨z,hz,hv⟩ := runWP g
  rw [hz, UScalar.eq_of_val_eq (i:=z) (j:=u (x+y)) (by rw [hv,uv (by omega),uv (by omega),uv h])]

theorem mulU (x y : Nat) (hx : x ≤ 4294967295) (hy : y ≤ 4294967295)
    (h : x*y ≤ 4294967295) : u x * u y = ok (u (x*y)) := by
  have g := UScalar.mul_spec (x:=u x) (y:=u y) (by rw [uv hx,uv hy]; unfold UScalar.max; exact h)
  obtain ⟨z,hz,hv⟩ := runWP g
  rw [hz, UScalar.eq_of_val_eq (i:=z) (j:=u (x*y)) (by rw [hv,uv hx,uv hy,uv h])]

theorem remU (x : Nat) (hx : x ≤ 4294967295) : u x % 65521#u32 = ok (u (x%65521)) := by
  have g := UScalar.rem_spec (u x) (y:=65521#u32) (by decide)
  obtain ⟨z,hz,hv⟩ := runWP g
  rw [hz, UScalar.eq_of_val_eq (i:=z) (j:=u (x%65521)) (by
    rw [hv,uv hx,uv (by omega)]; rfl)]

theorem subU (x : Nat) (hx : x ≤ 65520) : 65521#u32 - u x = ok (u (65521-x)) := by
  have g := UScalar.sub_spec (x:=65521#u32) (y:=u x) (by
    rw [uv (by omega)]; exact Nat.le_succ_of_le hx)
  obtain ⟨z,hz,hv,_⟩ := runWP g
  rw [hz, UScalar.eq_of_val_eq (i:=z) (j:=u (65521-x)) (by
    rw [hv,uv (by omega),uv (by omega)]; rfl)]

theorem widen16 (x : Std.U16) : core.convert.num.FromU32U16.from x = u x.val := by
  apply UScalar.eq_of_val_eq
  rw [uv (by scalar_tac)]
  scalar_tac

theorem cast32 (x : Std.Usize) (h : x.val ≤ 4294967295) : UScalar.cast .U32 x = u x.val := by
  apply UScalar.eq_of_val_eq
  rw [uv h]
  scalar_tac
end VcAdler2Aeneas
