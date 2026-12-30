module
public import VcAdler2Aeneas.Outer
public import VcAdler2Aeneas.Recombine
public import VcAdler2Aeneas.Split

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo.Adler32 core.slice.iter
set_option maxHeartbeats 1500000 in
theorem total : Stmt1_ComputeTotalAndRfc1950 := by
  intro s bytes
  let a := s.a.val
  let b := s.b.val
  have ha : a ≤ 65535 := by unfold a; scalar_tac
  have hb : b ≤ 65535 := by unfold b; scalar_tac
  obtain ⟨m,n,pre,tail,hm,hn,hsp,hbytes,hpre,htail⟩ := splitInput bytes
  obtain ⟨sz,hsize,hsz⟩ := chunkSize
  obtain ⟨it,hch,hflat,hl,hr,hcs⟩ := split4 pre hpre sz hsz
  obtain ⟨out,hloop,d,p,q,rfl,hd,hp,hq,hv⟩ := runWP (outer it sz hsz hcs a b ha hb)
  obtain ⟨j,t,v,hj,he,ht,hv',g⟩ := block it.remainder a d p q _ hl hr hp hq hv
  let len := it.remainder.val.length
  have hh : d+len*a ≤ 4294967295 := productBound hl ha hd
  -- The scalar contribution is deferred until the end of each block.
  let e := (d+len*a)%65521
  let A := t.red
  let B := v.red
  let C := A.correct B
  have he' : e ≤ 65520 := by unfold e; omega
  have hA : A.bounded 65520 := t.red_bound
  have hB : B.bounded 65520 := v.red_bound
  have hC : C.bounded 458647 := by
    unfold C Four.correct Four.bounded
    dsimp
    unfold Four.bounded at hB
    omega
  have hsum : a + A.sum ≤ 327615 := by
    unfold Four.sum
    unfold Four.bounded at hA
    omega
  have hsum' : e + C.sum ≤ 2000000 := by
    unfold Four.sum
    unfold Four.bounded at hC
    omega
  -- Recombine the four reduced lanes before folding the final 0 to 3 bytes.
  have hview := view_finish (view_red g) hA
  obtain ⟨f,k,hend,hf,hk,hfinal⟩ := tailLoop tail 0 (a+A.sum) (e+C.sum) tail.val
    (by simp) (by omega) (by omega) _ hview
  have target : rfc1950Fold a b bytes.val =
      tail.val.foldl rfc1950Step (it.remainder.val.foldl rfc1950Step
        ((flat it.chunks).foldl rfc1950Step (a%65521,b%65521))) := by
    unfold rfc1950Fold ADLER_MOD
    rw [← hbytes,← hflat,List.foldl_append,List.foldl_append]
  rw [← target] at hfinal
  have norm : Normal (rfc1950Fold a b bytes.val) :=
    fold_normal _ _ ⟨Nat.mod_lt _ (by decide : 0 < 65521),Nat.mod_lt _ (by decide : 0 < 65521)⟩
  have fin := finish hfinal norm
  refine ⟨⟨UScalar.cast .U16 (u (f%65521)),UScalar.cast .U16 (u (k%65521))⟩,?_,?_⟩
  · have hc : UScalar.cast .U32 it.remainder.len = u len := by
      rw [cast32 _ (by rw [Slice.len_val]; unfold Slice.length; omega),Slice.len_val]
    have re (x : Nat) (hx : x ≤ 4294967295) :
        u x % compute.MOD = ok (u (x%65521)) := by rw [compute.MOD]; exact remU x hx
    have wa : core.convert.num.FromU32U16.from s.a = u a := widen16 _
    have wb : core.convert.num.FromU32U16.from s.b = u b := widen16 _
    simp [compute,lift,wa,wb,zeros,hm,hn,hsp,hsize,hch,ChunksExact.getRemainder,hloop,
      hj,he,hc,mulU len a (by unfold len; omega) (by omega) (by omega),
      addU _ _ hh,vecMod _ ht,vecMod _ hv',re _ hh,times4 _ v.red_bound]
    have sa := sumVec A a (by omega)
    have sb := sumVecB C e (by omega)
    unfold enc at sa sb
    unfold C Four.correct at sb hend
    have ey : t.red = A := rfl
    have ez : v.red = B := rfl
    have ee : (d+len*a)%65521 = e := rfl
    unfold Four.bounded at hA hB
    simp (disch := omega) only [ey,ez,ee,enc,idx1,idx2,idx3,upd1,upd2,upd3,
      compute.MOD,subU,bind_ok,show 2#u32 = u 2 from rfl,show 3#u32 = u 3 from rfl,
      mulU,addU,core.slice.Slice.iter,sa,sb,hend]
    simp [remU f (by omega),remU k (by omega)]
  · dsimp only
    rw [castLow _ (by omega),castLow _ (by omega)]
    exact ⟨fin.1,fin.2,by unfold ADLER_MOD; omega,by unfold ADLER_MOD; omega⟩

theorem sliceCorrect : Stmt2_Adler32SliceEqRfc1950 := by
  intro xs
  obtain ⟨s,h,ha,hb,_,_⟩ := total ⟨1#u16,0#u16⟩ xs
  refine ⟨pack s,?_,?_⟩
  · simp [adler2.adler32_slice,adler2.Adler32.new,adler2.Adler32.Insts.CoreDefaultDefault.default,
      adler2.Adler32.write_slice,h,checksumPack]
  · rw [packVal,ha,hb]
    rfl

theorem stateEq (s t : adler2.Adler32) (ha : s.a.val = t.a.val) (hb : s.b.val = t.b.val) :
    s = t := by
  cases s
  cases t
  exact congrArg₂ adler2.Adler32.mk (UScalar.eq_of_val_eq ha) (UScalar.eq_of_val_eq hb)

theorem streaming : Stmt3_StreamingResumeHom := by
  intro s xs ys xy h
  obtain ⟨t,ht,ta,tb,la,lb⟩ := total s xs
  obtain ⟨v,hv,va,vb,_,_⟩ := total t ys
  obtain ⟨w,hw,wa,wb,_,_⟩ := total s xy
  have he : rfc1950Fold s.a.val s.b.val xy.val = rfc1950Fold t.a.val t.b.val ys.val := by
    unfold rfc1950Fold
    rw [h,List.foldl_append,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb,ta,tb]
    rfl
  rw [he] at wa wb
  have evw := stateEq v w (va.trans wa.symm) (vb.trans wb.symm)
  simp [adler2.Adler32.write_slice,ht,checksumPack,resumePack,hv,hw,evw]
end VcAdler2Aeneas
