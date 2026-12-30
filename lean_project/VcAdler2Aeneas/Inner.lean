module
public import VcAdler2Aeneas.Chunks
public import VcAdler2Aeneas.Vectors

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo.Adler32 core.slice.iter
theorem inner (cs : List Bytes) (r : Bytes) (k a b : Nat) (p q : Four) (s : Nat × Nat)
    (hs : Sized 4 cs) (hk : k+cs.length ≤ 5552)
    (hp : p.bounded (65520+255*k)) (hq : q.bounded (worstCaseBVec k)) (hv : View a b p q s) :
    ∃ t v : Four, compute_loop1 ⟨cs,r⟩ (enc p) (enc q) = ok (enc t,enc v) ∧
      t.bounded 4294967295 ∧ v.bounded 4294967295 ∧
      View a (b+(flat cs).length*a) t v ((flat cs).foldl rfc1950Step s) := by
  induction cs generalizing k b p q s with
  | nil =>
    have h := sharp.1 k (by simpa using hk)
    refine ⟨p,q,?_,?_,?_,?_⟩
    · unfold compute_loop1
      rw [loop.eq_1]
      simp [compute_loop1.body,IteratorChunksExact.next]
    · simp only [List.length_nil] at hk
      unfold Four.bounded at hp ⊢
      omega
    · unfold Four.bounded at hq ⊢
      omega
    · simpa [flat] using hv
  | cons c cs ih =>
    have hc := hs c (by simp)
    obtain ⟨x,y,z,w,he⟩ : ∃ x y z w, c.val = [x,y,z,w] := by
      revert hc
      generalize c.val = xs
      intro hx
      match xs with
      | [x,y,z,w] => exact ⟨x,y,z,w,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hx
    simp only [List.length_cons] at hk
    have hu : (quad x y z w).bounded 255 := by
      unfold Four.bounded quad
      dsimp
      scalar_tac
    have ht := Four.plus_bound hp hu
    rw [show 65520+255*k+255 = 65520+255*(k+1) by omega] at ht
    have hj := Four.plus_bound hq ht
    rw [worstSucc] at hj
    have h1 := sharp.1 (k+1) (by omega)
    have h2 : (p.plus (quad x y z w)).bounded 4294967295 := by
      exact ⟨le_trans ht.1 (by omega),le_trans ht.2.1 (by omega),
        le_trans ht.2.2.1 (by omega), le_trans ht.2.2.2 (by omega)⟩
    have h3 : (q.plus (p.plus (quad x y z w))).bounded 4294967295 := by
      exact ⟨le_trans hj.1 h1,le_trans hj.2.1 h1,le_trans hj.2.2.1 h1,le_trans hj.2.2.2 h1⟩
    obtain ⟨t,v,hloop,ht',hv',hview⟩ := ih (k+1) (b+4*a) _ _ _
      (fun d hd => hs d (by simp [hd])) (by omega) ht hj (view_quad hv x y z w)
    refine ⟨t,v,?_,ht',hv',?_⟩
    · unfold compute_loop1
      rw [loop.eq_1]
      simp [compute_loop1.body,IteratorChunksExact.next,vecFrom c x y z w he,
        vecAdd _ _ h2,vecAdd _ _ h3]
      exact hloop
    · change View a (b+(c.val ++ flat cs).length*a) t v ((c.val ++ flat cs).foldl rfc1950Step s)
      rw [List.foldl_append,List.length_append,hc,he,Nat.add_mul,← Nat.add_assoc]
      exact hview
end VcAdler2Aeneas
