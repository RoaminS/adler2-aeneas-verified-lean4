module
public import VcAdler2Aeneas.Inner

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
namespace VcAdler2Aeneas

open adler2.algo.Adler32 core.slice.iter
theorem block (c : Bytes) (a b : Nat) (p q : Four) (s : Nat × Nat)
    (hl : c.val.length ≤ 22208) (hm : c.val.length % 4 = 0)
    (hp : p.bounded 65520) (hq : q.bounded 65520) (hv : View a b p q s) :
    ∃ (it : Ch) (t v : Four), core.slice.Slice.chunks_exact c 4#usize = ok it ∧
      compute_loop1 it (enc p) (enc q) = ok (enc t,enc v) ∧
      t.bounded 4294967295 ∧ v.bounded 4294967295 ∧
      View a (b+c.val.length*a) t v (c.val.foldl rfc1950Step s) := by
  obtain ⟨⟨cs,r⟩,he,hf,_,hr,hs⟩ := chunks c 4#usize (by simp)
  simp only [show (4#usize).val = 4 by simp] at hr hs
  have hr' : r.val = [] := List.eq_nil_of_length_eq_zero (hr.trans hm)
  change flat cs ++ r.val = c.val at hf
  rw [hr',List.append_nil] at hf
  have hl' := flatLen hs
  simp only [hf] at hl'
  obtain ⟨t,v,ht,ht',hv',g⟩ := inner cs r 0 a b p q s hs (by omega) hp hq hv
  rw [hf] at g
  exact ⟨_,t,v,he,ht,ht',hv',g⟩

theorem productBound {n a b : Nat} (hn : n ≤ 22208) (ha : a ≤ 65535) (hb : b ≤ 65535) :
    b+n*a ≤ 4294967295 := by
  have := Nat.mul_le_mul hn ha
  omega
end VcAdler2Aeneas
