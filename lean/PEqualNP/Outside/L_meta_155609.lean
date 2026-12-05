import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155609_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155609_aux

theorem PEqualNP.Outside.L_meta_155609 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18059698392751206400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155609_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155609_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
