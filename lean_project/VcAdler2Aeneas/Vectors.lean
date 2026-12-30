module
public import VcAdler2Aeneas.Ops

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo adler2.algo.U32X4.Insts
theorem vecAdd (p q : Four) (h : (p.plus q).bounded 4294967295) :
    CoreOpsArithAddAssignU32X4.add_assign (enc p) (enc q) = ok (enc (p.plus q)) := by
  rcases h with ⟨hx,hy,hz,hw⟩
  simp only [Four.plus] at hx hy hz hw
  simp only [CoreOpsArithAddAssignU32X4.add_assign, enc, Four.plus, bind_ok,
    idx0, idx1, idx2, idx3, upd0, upd1, upd2, upd3, addU _ _ hx, addU _ _ hy, addU _ _ hz, addU _ _ hw]

theorem vecMod (p : Four) (h : p.bounded 4294967295) :
    CoreOpsArithRemAssignU32.rem_assign (enc p) Adler32.compute.MOD = ok (enc p.red) := by
  rcases h with ⟨hx,hy,hz,hw⟩
  simp only [CoreOpsArithRemAssignU32.rem_assign, enc, Four.red, bind_ok, Adler32.compute.MOD,
    idx0, idx1, idx2, idx3, upd0, upd1, upd2, upd3, remU _ hx, remU _ hy, remU _ hz, remU _ hw]

theorem vecFrom (c : Slice Std.U8) (x y z w : Std.U8) (h : c.val = [x,y,z,w]) :
    U32X4.from c = ok (enc (quad x y z w)) := by
  simp [U32X4.from, Slice.index_usize, h, lift, widen, enc, vec, quad]
end VcAdler2Aeneas
