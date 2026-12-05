import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155596_aux

theorem PEqualNP.Outside.L_meta_155596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703325695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155596_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155596_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
