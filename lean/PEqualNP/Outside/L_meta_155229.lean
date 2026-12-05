import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155229_aux

theorem PEqualNP.Outside.L_meta_155229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153139519149350912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155229_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155229_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
