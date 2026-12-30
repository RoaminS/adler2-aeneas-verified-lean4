module
public import VcAdler2Aeneas.Vectors
public import VcAdler2Aeneas.Pack
public import VcAdler2Aeneas.Tail

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo adler2.algo.Adler32 adler2.algo.U32X4.Insts
theorem times4 (p : Four) (h : p.bounded 65520) :
    CoreOpsArithMulAssignU32.mul_assign (enc p) 4#u32 =
      ok (vec (p.x*4) (p.y*4) (p.z*4) (p.w*4)) := by
  rcases h with ⟨hx,hy,hz,hw⟩
  have four : 4#u32 = u 4 := rfl
  simp (disch := omega) only [CoreOpsArithMulAssignU32.mul_assign,enc,four,bind_ok,
    idx0,idx1,idx2,idx3,upd0,upd1,upd2,upd3,mulU]

theorem sumVec (p : Four) (a : Nat) (h : a+p.sum ≤ 4294967295) :
    compute_loop2 ⟨Array.to_slice (enc p),0⟩ (u a) = ok (u (a+p.sum)) := by
  have e : (Array.to_slice (enc p)).val.drop 0 = [p.x,p.y,p.z,p.w].map u := by
    simp [enc,vec,Array.to_slice]
  have hsum : [p.x,p.y,p.z,p.w].sum = p.sum := by simp [Four.sum,Nat.add_assoc]
  rw [← hsum] at h ⊢
  exact sumLoop _ _ _ _ e h

theorem sumVecB (p : Four) (a : Nat) (h : a+p.sum ≤ 4294967295) :
    compute_loop3 ⟨Array.to_slice (enc p),0⟩ (u a) = ok (u (a+p.sum)) :=
  sumVec p a h

theorem zeros : Array.repeat 4#usize 0#u32 = enc zero4 := by
  simp [Array.repeat,enc,zero4,vec,Array.make]
  rfl

theorem castLow (x : Nat) (h : x < 65536) : (UScalar.cast .U16 (u x)).val = x := by
  rw [lowVal,uv (by omega),Nat.mod_eq_of_lt h]
end VcAdler2Aeneas
