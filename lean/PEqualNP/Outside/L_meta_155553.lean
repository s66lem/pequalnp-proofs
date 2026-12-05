import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155553_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155553_aux

theorem PEqualNP.Outside.L_meta_155553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360329937284278920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155553_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155553_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
