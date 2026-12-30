module
public import VcAdler2Aeneas.Ops
public import VcAdler2Aeneas.Chunks

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo.Adler32
theorem chunkSize : ∃ sz : Std.Usize, compute.CHUNK_SIZE = ok sz ∧ sz.val = 22208 := by
  unfold compute.CHUNK_SIZE
  obtain ⟨z,e,h⟩ := runWP (UScalar.mul_spec (x:=5552#usize) (y:=4#usize) (by scalar_tac))
  exact ⟨z,e,by simpa using h⟩

theorem splitInput (s : Bytes) :
    ∃ (m n : Std.Usize) (pre tail : Bytes),
      s.len % 4#usize = ok m ∧ s.len - m = ok n ∧
      core.slice.Slice.split_at s n = ok (pre,tail) ∧
      pre.val ++ tail.val = s.val ∧ pre.val.length % 4 = 0 ∧ tail.val.length ≤ 3 := by
  obtain ⟨m,hm,hm'⟩ := runWP (UScalar.rem_spec s.len (y:=4#usize) (by simp))
  simp at hm'
  have hg : m.val ≤ s.len.val := by rw [hm', Slice.len_val]; exact Nat.mod_le _ _
  obtain ⟨n,hn,hn',_⟩ := runWP (UScalar.sub_spec hg)
  rw [Slice.len_val] at hn'
  have hle : n.val ≤ s.length := by omega
  refine ⟨m,n,?_⟩
  unfold core.slice.Slice.split_at
  rw [dite_eq_left hle]
  refine ⟨_,_,hm,hn,rfl,?_⟩
  simp [List.splitAt_eq, Nat.min_eq_left hle]
  unfold Slice.length at *
  omega

theorem split4 (pre : Bytes) (h : pre.val.length % 4 = 0) (sz : Std.Usize) (hs : sz.val = 22208) :
    ∃ it : Ch, core.slice.Slice.chunks_exact pre sz = ok it ∧
      flat it.chunks ++ it.remainder.val = pre.val ∧
      it.remainder.val.length ≤ 22208 ∧ it.remainder.val.length % 4 = 0 ∧
      Sized 22208 it.chunks := by
  obtain ⟨it,he,hf,hl,hr,hc⟩ := chunks pre sz (by omega)
  rw [hs] at hl hr hc
  refine ⟨it,he,hf,by omega,?_,hc⟩
  rw [hr,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 22208)]
  exact h
end VcAdler2Aeneas
